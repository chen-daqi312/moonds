// Unit pcc6bc39690: Participant over loopback UDP, plus Endpoint / RTPSWriter definitions.
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <cstdio>
#include <cstring>

#include "moonds/rtps/Participant.hpp"

using namespace moonds::rtps;
static int fails = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++fails; } } while (0)

static Locator_t loopback(uint32_t port) {
    Locator_t l; l.port = port;
    l.address[12] = 127; l.address[15] = 1;
    return l;
}

int main() {
    // Receiver on an ephemeral loopback port.
    int rx = ::socket(AF_INET, SOCK_DGRAM, 0);
    sockaddr_in a; std::memset(&a, 0, sizeof(a));
    a.sin_family = AF_INET; a.sin_addr.s_addr = htonl(INADDR_LOOPBACK); a.sin_port = 0;
    CHECK(::bind(rx, reinterpret_cast<sockaddr*>(&a), sizeof(a)) == 0);
    socklen_t len = sizeof(a);
    ::getsockname(rx, reinterpret_cast<sockaddr*>(&a), &len);
    timeval tv{2, 0};
    ::setsockopt(rx, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    Locator_t dest = loopback(ntohs(a.sin_port));

    GuidPrefix_t prefix; prefix.value[0] = 9;
    Participant p(prefix);
    CHECK(p.isOpen());
    CHECK(p.guidPrefix.value[0] == 9);

    CDRMessage_t msg;
    msg.buffer = {'R', 'T', 'P', 'S', 1, 2, 3};
    msg.w_pos = 7;
    CHECK(p.sendSync(&msg, nullptr, dest));
    octet buf[64];
    ssize_t n = ::recv(rx, buf, sizeof(buf), 0);
    CHECK(n == 7 && std::memcmp(buf, msg.buffer.data(), 7) == 0);

    // Rejected sends.
    CDRMessage_t empty;
    CHECK(!p.sendSync(nullptr, nullptr, dest));
    CHECK(!p.sendSync(&empty, nullptr, dest));
    Locator_t bad = dest; bad.kind = 16;
    CHECK(!p.sendSync(&msg, nullptr, bad));
    bad = dest; bad.port = 70000;
    CHECK(!p.sendSync(&msg, nullptr, bad));

    // A writer sends through the participant.
    GUID_t g; g.guidPrefix = prefix; g.entityId = EntityId_t(0, 0, 1, 3);
    StatelessWriter w(g, NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 3);
    w.send_fn = p.senderFor(&w);
    CHECK(w.send_fn(dest, msg));
    n = ::recv(rx, buf, sizeof(buf), 0);
    CHECK(n == 7);

    // RTPSWriter::new_change issues consecutive sequence numbers; Endpoint keeps its arguments.
    CHECK(w.guid == g && w.stateKind == STATELESS);
    CacheChange_t c1 = w.new_change(ALIVE, {1}, InstanceHandle_t{});
    CacheChange_t c2 = w.new_change(ALIVE, {2}, InstanceHandle_t{});
    CHECK(toInt64(c1.sequenceNumber) == 1 && toInt64(c2.sequenceNumber) == 2 && c2.writerGUID == g);
    ::close(rx);
    std::printf("%s\n", fails ? "FAILED" : "ok");
    return fails ? 1 : 0;
}

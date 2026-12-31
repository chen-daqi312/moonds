// moonds — Participant (clean-room; RTPS 2.1 §8.5).
#include "moonds/rtps/Participant.hpp"

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <cstring>

#include "moonds/rtps_error_codes.h"

namespace moonds {
namespace rtps {

Participant::Participant(const GuidPrefix_t& prefix) : guidPrefix(prefix), sendSocket(-1) {
    // A failed socket() leaves the participant closed; sendSync then reports false.
    sendSocket = ::socket(AF_INET, SOCK_DGRAM, 0);
}

Participant::~Participant() {
    if (sendSocket >= 0) {
        ::close(sendSocket);
        sendSocket = -1;
    }
}

bool Participant::sendSync(const CDRMessage_t* msg, Endpoint* /*pend*/, const Locator_t& destination) {
    if (msg == nullptr || msg->buffer.empty() || destination.kind != LOCATOR_KIND_UDPv4 ||
        destination.port > 65535u)
        return false;
    std::lock_guard<std::mutex> lock(sendMutex);
    if (sendSocket < 0) return false;
    sockaddr_in to;
    std::memset(&to, 0, sizeof(to));
    to.sin_family = AF_INET;
    to.sin_port = htons(static_cast<uint16_t>(destination.port));
    // A UDPv4 locator keeps the IPv4 address in the last four of its sixteen octets.
    std::memcpy(&to.sin_addr, &destination.address[12], 4);
    const ssize_t n = ::sendto(sendSocket, msg->buffer.data(), msg->buffer.size(), 0,
                               reinterpret_cast<const sockaddr*>(&to), sizeof(to));
    return n == static_cast<ssize_t>(msg->buffer.size());
}

bool Participant::isWriterKind(const Endpoint& e) {
    const octet k = e.guid.entityId.value[3] & 0x0F;
    return k == 0x02 || k == 0x03;
}

bool Participant::isReaderKind(const Endpoint& e) {
    const octet k = e.guid.entityId.value[3] & 0x0F;
    return k == 0x04 || k == 0x07;
}

int Participant::addWriter(Endpoint* w) {
    if (w == nullptr || !isWriterKind(*w)) return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
    writerList.push_back(w);
    return 0;
}

int Participant::addReader(Endpoint* r) {
    if (r == nullptr || !isReaderKind(*r)) return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
    readerList.push_back(r);
    return 0;
}

StatelessWriter::SendFn Participant::senderFor(Endpoint* writer) {
    return [this, writer](const Locator_t& l, const CDRMessage_t& m) { return sendSync(&m, writer, l); };
}

}  // namespace rtps
}  // namespace moonds

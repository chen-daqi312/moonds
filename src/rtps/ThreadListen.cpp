// moonds — ThreadListen (clean-room; RTPS 2.1 §9.6 UDP PSM).
#include "moonds/rtps/ThreadListen.hpp"

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <algorithm>
#include <cstring>

#include "moonds/rtps/RTPSReader.hpp"
#include "moonds/rtps/RTPSWriter.hpp"

namespace moonds {
namespace rtps {

ThreadListen::ThreadListen(const GuidPrefix_t& participantGuidPrefix, Handler handler_)
    : participantPrefix(participantGuidPrefix),
      handler(std::move(handler_)),
      receiver(),
      bound(),
      listenSocket(-1),
      running(false),
      received(0),
      accepted(0) {}

ThreadListen::~ThreadListen() {
    running = false;
    if (worker.joinable()) worker.join();
    if (listenSocket >= 0) {
        ::close(listenSocket);
        listenSocket = -1;
    }
    std::lock_guard<std::mutex> lock(assocMutex);
    for (RTPSWriter* w : writers)
        if (w->threadListen == this) w->threadListen = nullptr;
    for (RTPSReader* r : readers)
        if (r->threadListen == this) r->threadListen = nullptr;
}

namespace {
// Records `e` in `list` once and points its back-pointer at `self`; refuses an endpoint owned elsewhere.
template <typename E>
bool attach(std::vector<E*>& list, E* e, ThreadListen* self) {
    if (e == nullptr) return false;
    if (e->threadListen != nullptr && e->threadListen != self) return false;
    if (std::find(list.begin(), list.end(), e) == list.end()) list.push_back(e);
    e->threadListen = self;
    return true;
}
// Removes every entry of `list` with this GUID, clearing the back-pointers; true if any was removed.
template <typename E>
bool detach(std::vector<E*>& list, const GUID_t& guid, ThreadListen* self) {
    const auto mid = std::stable_partition(list.begin(), list.end(),
                                           [&guid](const E* e) { return !(e->guid == guid); });
    const bool any = mid != list.end();
    for (auto it = mid; it != list.end(); ++it)
        if ((*it)->threadListen == self) (*it)->threadListen = nullptr;
    list.erase(mid, list.end());
    return any;
}
}  // namespace

bool ThreadListen::addWriter(RTPSWriter* w) {
    std::lock_guard<std::mutex> lock(assocMutex);
    return attach(writers, w, this);
}

bool ThreadListen::addReader(RTPSReader* r) {
    std::lock_guard<std::mutex> lock(assocMutex);
    return attach(readers, r, this);
}

bool ThreadListen::removeEndpoint(const GUID_t& guid) {
    std::lock_guard<std::mutex> lock(assocMutex);
    const bool w = detach(writers, guid, this);
    const bool r = detach(readers, guid, this);
    return w || r;
}

std::vector<RTPSWriter*> ThreadListen::assocWriters() const {
    std::lock_guard<std::mutex> lock(assocMutex);
    return writers;
}

std::vector<RTPSReader*> ThreadListen::assocReaders() const {
    std::lock_guard<std::mutex> lock(assocMutex);
    return readers;
}

bool ThreadListen::hasEndpoints() const {
    std::lock_guard<std::mutex> lock(assocMutex);
    return !writers.empty() || !readers.empty();
}

bool ThreadListen::init_thread(const Locator_t& locator) {
    if (listenSocket >= 0 || locator.kind != LOCATOR_KIND_UDPv4 || locator.port > 65535u) return false;
    const int fd = ::socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0) return false;
    const int on = 1;
    ::setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &on, sizeof(on));
    // A receive timeout lets listen() notice a stop request.
    timeval tv;
    tv.tv_sec = 0;
    tv.tv_usec = 50000;
    ::setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    sockaddr_in a;
    std::memset(&a, 0, sizeof(a));
    a.sin_family = AF_INET;
    a.sin_port = htons(static_cast<uint16_t>(locator.port));
    std::memcpy(&a.sin_addr, &locator.address[12], 4);
    socklen_t len = sizeof(a);
    if (::bind(fd, reinterpret_cast<sockaddr*>(&a), sizeof(a)) != 0 ||
        ::getsockname(fd, reinterpret_cast<sockaddr*>(&a), &len) != 0) {
        ::close(fd);
        return false;
    }
    bound = locator;
    bound.port = ntohs(a.sin_port);
    listenSocket = fd;
    running = true;
    worker = std::thread([this] { listen(); });
    return true;
}

void ThreadListen::listen() {
    std::vector<octet> buf(65536);
    while (running.load()) {
        sockaddr_in from;
        socklen_t flen = sizeof(from);
        const ssize_t n = ::recvfrom(listenSocket, buf.data(), buf.size(), 0,
                                     reinterpret_cast<sockaddr*>(&from), &flen);
        if (n <= 0) continue;  // timeout or error: look at the stop flag again
        received.fetch_add(1);
        // The sender's address as a locator address: IPv4 in the last four of sixteen octets.
        octet address[16] = {0};
        std::memcpy(&address[12], &from.sin_addr, 4);
        if (receiver.processMsg(participantPrefix, address, buf.data(), static_cast<short>(toShort(static_cast<uint32_t>(n))))) {
            accepted.fetch_add(1);
            if (handler) handler(receiver);
        }
    }
}

}  // namespace rtps
}  // namespace moonds

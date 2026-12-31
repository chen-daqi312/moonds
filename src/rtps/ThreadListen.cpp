// moonds — ThreadListen (clean-room; RTPS 2.1 §9.6 UDP PSM).
#include "moonds/rtps/ThreadListen.hpp"

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <cstring>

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

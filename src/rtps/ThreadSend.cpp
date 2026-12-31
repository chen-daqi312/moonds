// moonds — ThreadSend (clean-room; RTPS 2.1 §9.6 UDP PSM).
#include "moonds/rtps/ThreadSend.hpp"

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <cstring>

namespace moonds {
namespace rtps {

ThreadSend::ThreadSend() : sendSocket(-1) {
    // A failed socket() leaves the sender closed; sendSync then reports false.
    sendSocket = ::socket(AF_INET, SOCK_DGRAM, 0);
}

ThreadSend::~ThreadSend() {
    if (sendSocket >= 0) {
        ::close(sendSocket);
        sendSocket = -1;
    }
}

bool ThreadSend::sendSync(const CDRMessage_t* msg, Endpoint* /*pend*/, const Locator_t& destination) {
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

}  // namespace rtps
}  // namespace moonds

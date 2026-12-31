// moonds — ThreadSend (clean-room): the UDP send socket shared by a process's endpoints.
#pragma once
#include <mutex>

#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/Endpoint.hpp"

namespace moonds {
namespace rtps {

class ThreadSend {
public:
    ThreadSend();
    ~ThreadSend();
    ThreadSend(const ThreadSend&) = delete;
    ThreadSend& operator=(const ThreadSend&) = delete;

    /// Sends the written bytes of msg to a UDPv4 locator, serialised by the send mutex.
    /// `pend` is the endpoint on whose behalf the message goes out (may be null).
    /// False for a null/empty message, a non-UDPv4 locator, an unopened socket or a short send.
    bool sendSync(const CDRMessage_t* msg, Endpoint* pend, const Locator_t& destination);

    bool isOpen() const { return sendSocket >= 0; }

private:
    int sendSocket;
    std::mutex sendMutex;
};

}  // namespace rtps
}  // namespace moonds

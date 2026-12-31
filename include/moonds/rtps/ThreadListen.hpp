// moonds — ThreadListen (clean-room): a UDP listening thread feeding a MessageReceiver.
#pragma once
#include <atomic>
#include <cstdint>
#include <functional>
#include <thread>

#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/MessageReceiver.hpp"

namespace moonds {
namespace rtps {

class ThreadListen {
public:
    /// Called on the listening thread after a datagram was admitted by the receiver.
    using Handler = std::function<void(const MessageReceiver&)>;

    explicit ThreadListen(const GuidPrefix_t& participantGuidPrefix, Handler handler = nullptr);
    ~ThreadListen();
    ThreadListen(const ThreadListen&) = delete;
    ThreadListen& operator=(const ThreadListen&) = delete;

    /// Binds a UDP socket to the locator (port 0 picks a free port) and starts the thread running
    /// listen(). False for a non-UDPv4 locator, a port above 65535, a bind failure or a second call.
    bool init_thread(const Locator_t& locator);

    /// The loop of the thread: receive a datagram, hand it to the receiver, repeat until stopped.
    void listen();

    /// The locator actually bound (the real port when init_thread was given port 0).
    const Locator_t& locator() const { return bound; }
    bool isListening() const { return running.load(); }
    uint64_t receivedCount() const { return received.load(); }
    uint64_t acceptedCount() const { return accepted.load(); }

private:
    GuidPrefix_t participantPrefix;
    Handler handler;
    MessageReceiver receiver;
    Locator_t bound;
    int listenSocket;
    std::atomic<bool> running;
    std::atomic<uint64_t> received;
    std::atomic<uint64_t> accepted;
    std::thread worker;
};

}  // namespace rtps
}  // namespace moonds

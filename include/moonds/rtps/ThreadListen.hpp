// moonds — ThreadListen (clean-room): a UDP listening thread feeding a MessageReceiver.
#pragma once
#include <atomic>
#include <cstdint>
#include <functional>
#include <mutex>
#include <thread>
#include <vector>

#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/MessageReceiver.hpp"

namespace moonds {
namespace rtps {

class RTPSReader;  // a reader fed by this thread (RTPSReader.hpp)
class RTPSWriter;  // a writer whose acknowledgements arrive on this thread (RTPSWriter.hpp)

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

    /// Attaches a writer: recorded once, and its Endpoint::threadListen points here.
    /// False for nullptr or a writer already attached to a different thread.
    bool addWriter(RTPSWriter* w);
    /// Attaches a reader: recorded once, and its Endpoint::threadListen points here.
    /// False for nullptr or a reader already attached to a different thread.
    bool addReader(RTPSReader* r);
    /// Detaches the endpoint with this GUID from both lists and clears its back-pointer.
    /// False (nothing changed) when no attached endpoint has the GUID.
    bool removeEndpoint(const GUID_t& guid);
    /// Copies of the attached lists, taken under the association mutex.
    std::vector<RTPSWriter*> assocWriters() const;
    std::vector<RTPSReader*> assocReaders() const;
    /// True while at least one writer or reader is attached.
    bool hasEndpoints() const;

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
    mutable std::mutex assocMutex;
    std::vector<RTPSWriter*> writers;
    std::vector<RTPSReader*> readers;
};

}  // namespace rtps
}  // namespace moonds

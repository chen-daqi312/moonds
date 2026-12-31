// moonds — RTPS Participant (clean-room; RTPS 2.1 §8.5). Owns the send socket of a process's endpoints.
#pragma once
#include <cstddef>
#include <mutex>

#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/Endpoint.hpp"
#include "moonds/rtps/StatelessWriter.hpp"

namespace moonds {
namespace rtps {

/// A participant: the GUID prefix shared by its endpoints and the UDP socket they send through.
class Participant {
public:
    explicit Participant(const GuidPrefix_t& guidPrefix);
    ~Participant();
    Participant(const Participant&) = delete;
    Participant& operator=(const Participant&) = delete;

    /// Sends the written bytes of msg to the UDPv4 locator, serialised by the send mutex.
    /// `pend` is the endpoint on whose behalf the message goes out (may be null).
    /// Returns false for a null/empty message, a non-UDPv4 locator, an unopened socket or a short send.
    bool sendSync(const CDRMessage_t* msg, Endpoint* pend, const Locator_t& destination);

    /// True while the send socket is open.
    bool isOpen() const { return sendSocket >= 0; }
    /// A StatelessWriter::SendFn that sends through this participant on behalf of `writer`.
    StatelessWriter::SendFn senderFor(Endpoint* writer);

    GuidPrefix_t guidPrefix;

private:
    int sendSocket;
    std::mutex sendMutex;
};

}  // namespace rtps
}  // namespace moonds

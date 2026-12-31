// moonds — RTPS Participant (clean-room; RTPS 2.1 §8.5). Owns the send socket of a process's endpoints.
#pragma once
#include <cstddef>
#include <mutex>
#include <vector>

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

    /// True when the endpoint's entityKind (RTPS 2.1 §9.3.1.2, low nibble 0x2/0x3) marks a writer.
    static bool isWriterKind(const Endpoint& e);
    /// True when the endpoint's entityKind (low nibble 0x4/0x7) marks a reader.
    static bool isReaderKind(const Endpoint& e);

    /// Adds a writer to this participant. Returns 0 on success,
    /// ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE when `w` is null or not a writer entity.
    int addWriter(Endpoint* w);
    /// Adds a reader to this participant. Returns 0 on success,
    /// ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE when `r` is null or not a reader entity.
    int addReader(Endpoint* r);

    const std::vector<Endpoint*>& writers() const { return writerList; }
    const std::vector<Endpoint*>& readers() const { return readerList; }

    GuidPrefix_t guidPrefix;

private:
    std::vector<Endpoint*> writerList;
    std::vector<Endpoint*> readerList;
    int sendSocket;
    std::mutex sendMutex;
};

}  // namespace rtps
}  // namespace moonds

// moonds — RTPS Participant (clean-room; RTPS 2.1 §8.5). Owns the send socket of a process's endpoints.
#pragma once
#include <cstddef>
#include <cstdint>
#include <memory>
#include <mutex>
#include <vector>

#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/Endpoint.hpp"
#include "moonds/rtps/RTPSReader.hpp"
#include "moonds/rtps/RTPSWriter.hpp"
#include "moonds/rtps/StatelessWriter.hpp"

namespace moonds {
namespace rtps {

/// A listen thread record: the locators it listens on and the endpoints attached to it.
struct ListenThread {
    LocatorList_t locList;
    std::vector<Endpoint*> assocWriters;
    std::vector<Endpoint*> assocReaders;
    /// True while a writer or a reader is attached.
    bool live() const { return !assocWriters.empty() || !assocReaders.empty(); }
};

/// addEndpoint: attaches `e` to `t` as a writer ('W') or a reader ('R'); returns 0, or
/// ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE for any other type character (nothing is attached).
int addEndpoint(ListenThread& t, Endpoint* e, char type);

/// Vendor id a moonds participant reports (ParticipantTestChecks [S2]: both bytes 0x2A).
constexpr VendorId_t PARTICIPANT_VENDORID{{{0x2A, 0x2A}}};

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

    /// Creates a new listen thread on `loc` with `e` attached (as moonds returns the thread, the
    /// endpoint is attached to it); nullptr when `type` is not 'W' or 'R'.
    ListenThread* addNewListenThread(const Locator_t& loc, Endpoint* e, char type);
    /// For every unicast then multicast locator of `e`: attach it to each listen thread already on
    /// that locator, or open a new thread for it. Returns 0 or ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE.
    int assignEnpointToListenThreads(Endpoint* e, char type);
    /// Builds a StatelessWriter from `params`, registers it as a writer and assigns it to the
    /// listen threads; the participant owns it. nullptr on failure.
    StatelessWriter* createStatelessWriter(const GUID_t& guid, const WriterParams& params);
    /// Builds a StatelessWriter under this participant's prefix whose entity id is the next value of
    /// the id counter (writer kind 0x03); ids handed out by one participant are pairwise distinct.
    StatelessWriter* createStatelessWriter(const WriterParams& params);
    /// The last endpoint id handed out by this participant; 0 for a new participant.
    uint32_t idCounter() const { return idCounterValue; }
    /// Removes the endpoint with this GUID from the writer then reader lists and from every listen
    /// thread, closing threads left without endpoints. false (nothing changed) when absent.
    bool removeEndpoint(const GUID_t& guid);

    /// Served: some listen thread listens on `loc` with `e` attached as `type` ('W' writer, 'R'
    /// reader). false for any other type character.
    bool isServed(const Endpoint* e, char type, const Locator_t& loc) const;
    /// True when every unicast and multicast locator of `e` is served for it.
    bool allLocatorsServed(const Endpoint* e, char type) const;

    const std::vector<std::unique_ptr<ListenThread>>& listenThreads() const { return threadListenList; }
    const std::vector<Endpoint*>& writers() const { return writerList; }
    const std::vector<Endpoint*>& readers() const { return readerList; }

    GuidPrefix_t guidPrefix;
    /// Protocol version this participant speaks (PROTOCOLVERSION, 2.1) — checked by ParticipantTest [S1].
    ProtocolVersion_t protocolVersion = PROTOCOLVERSION;
    /// Vendor id this participant reports (PARTICIPANT_VENDORID) — checked by ParticipantTest [S2].
    VendorId_t vendorId = PARTICIPANT_VENDORID;

private:
    std::vector<Endpoint*> writerList;
    std::vector<Endpoint*> readerList;
    std::vector<std::unique_ptr<ListenThread>> threadListenList;
    std::vector<std::unique_ptr<Endpoint>> ownedEndpoints;
    uint32_t idCounterValue = 0;
    int sendSocket;
    std::mutex sendMutex;
};

}  // namespace rtps
}  // namespace moonds

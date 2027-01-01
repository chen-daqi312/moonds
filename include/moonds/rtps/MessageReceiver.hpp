// moonds — RTPS message receiver interface (clean-room; behaviour from .einsteinOS/theory.md,
// MessageReceiverInterface).
#pragma once
#include <array>
#include <cstdint>
#include <vector>

#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/rtps_messages.hpp"

namespace moonds {
namespace rtps {

constexpr int32_t LOCATOR_KIND_UDPv4 = 1;
constexpr uint32_t LOCATOR_PORT_INVALID = 0;

/// A transport address: kind, port and a 16-octet address.
struct Locator_t {
    int32_t kind = LOCATOR_KIND_UDPv4;
    uint32_t port = LOCATOR_PORT_INVALID;
    std::array<octet, 16> address{};  // all zero = LOCATOR_ADDRESS_INVALID
};
constexpr std::array<octet, 16> LOCATOR_ADDRESS_INVALID{};

using LocatorList_t = std::vector<Locator_t>;

// Time_t (seconds, fraction) is declared in rtps_messages.hpp with SubmsgInfoTS_t.
constexpr Time_t TIME_INVALID{-1, 0xFFFFFFFFu};

// GUIDPREFIX_UNKNOWN (twelve zero octets) is declared in rtps_messages.hpp, next to GuidPrefix_t.

/// The value a received length takes as processMsg's `short` parameter: n mod 65536, read as signed.
/// Exact exactly when n <= 32767; always within [-32768, 32767].
constexpr int32_t toShort(uint32_t n) {
    return (n % 65536u) < 32768u ? static_cast<int32_t>(n % 65536u) : static_cast<int32_t>(n % 65536u) - 65536;
}
static_assert(toShort(32767) == 32767 && toShort(32768) == -32768 && toShort(40000) == 40000 - 65536,
              "short wraps at 32768");

/// The four octets every RTPS message starts with: 'R','T','P','S' = 82, 84, 80, 83.
constexpr std::array<octet, 4> RTPS_MAGIC{{82, 84, 80, 83}};
static_assert(RTPS_MAGIC[0] == 'R' && RTPS_MAGIC[1] == 'T' && RTPS_MAGIC[2] == 'P' && RTPS_MAGIC[3] == 'S', "RTPS");
/// True exactly when the buffer has at least four octets and they are RTPS_MAGIC.
inline bool rtpsMagicOk(const octet* b, size_t len) {
    return len >= 4 && b[0] == RTPS_MAGIC[0] && b[1] == RTPS_MAGIC[1] && b[2] == RTPS_MAGIC[2] && b[3] == RTPS_MAGIC[3];
}

/// Why a message or submessage was rejected (theory RtpsMessageReceiver.Err).
enum class ReceiverError : uint8_t {
    None = 0,
    TooShort,              // message shorter than the 20-octet header
    IncorrectHeader,       // no "RTPS" magic
    VersionUnsupported,    // major version above destVersion.major
    SubmsgHeaderTooShort,  // fewer than 4 octets left for a submessage header
    SubmsgLengthInvalid    // submessage body runs past the message end
};

/// readHeader: magic "RTPS" (else IncorrectHeader), major <= destMajor (else VersionUnsupported),
/// then minor, 2 vendor octets and the 12-octet prefix. H is written only on success.
bool readRtpsHeader(octet destMajor, const octet* buf, size_t len, Header_t* H, ReceiverError* err);

/// A submessage header as read off the wire (theory SubHdr).
struct SubmessageHeaderView {
    octet id = 0;
    octet flags = 0;
    uint16_t length = 0;
    Endianness_t endian = BIGEND;
};

/// endianOfFlags: flags bit 0 set = little-endian, clear = big-endian.
constexpr Endianness_t endianOfFlags(octet flags) { return (flags & 1u) ? LITTLEEND : BIGEND; }
/// decU16: the 16-bit value of (b0, b1) in the given byte order.
constexpr uint16_t decU16(Endianness_t e, octet b0, octet b1) {
    return e == BIGEND ? static_cast<uint16_t>(b0 * 256u + b1) : static_cast<uint16_t>(b1 * 256u + b0);
}

/// readSubmsgHeader: needs 4 octets at pos (else SubmsgHeaderTooShort); reads id, flags and the
/// length in the flags' byte order. *next is always pos + 4 on success.
bool readSubmsgHeader(const octet* buf, size_t len, size_t pos, SubmessageHeaderView* h, size_t* next,
                      ReceiverError* err);

/// step: one loop iteration. Reads the header; a body running past len is SubmsgLengthInvalid.
/// On success *body = pos + 4 and *next = *body + length, so pos + 4 <= *next <= len.
bool stepSubmessage(const octet* buf, size_t len, size_t pos, SubmessageHeaderView* h, size_t* body,
                    size_t* next, ReceiverError* err);

/// The handlers the receiver's submessage switch reaches (theory Handler).
enum class SubmessageHandler : uint8_t { Data, Gap, AckNack, Heartbeat, Pad, InfoDst, InfoSrc, InfoTs, InfoReply, InfoReplyIp4 };

/// dispatch result: handled by `handler`, or skipped by its length (theory Action).
struct SubmessageAction {
    bool handled = false;
    SubmessageHandler handler = SubmessageHandler::Pad;
};
inline bool operator==(const SubmessageAction& a, const SubmessageAction& b) {
    return a.handled == b.handled && (!a.handled || a.handler == b.handler);
}

/// dispatch: DATA, GAP, ACKNACK, HEARTBEAT, PAD, INFO_DST, INFO_SRC, INFO_TS, INFO_REPLY,
/// INFO_REPLY_IP4 go to their handlers; every other id (the *_FRAG ids included) is skipped.
SubmessageAction dispatchSubmessage(uint32_t id);

/// skipTo: a skipped submessage moves the cursor to the end of its body.
constexpr size_t skipTo(size_t body, const SubmessageHeaderView& h) { return body + h.length; }

/// One interpreted submessage: its header, where its body starts, and what dispatch decided.
struct DispatchedSubmessage {
    SubmessageHeaderView header;
    size_t body = 0;
    SubmessageAction action;
    /// Marked last: its span reaches the end of the message, so nothing after it is interpreted
    /// (theory MessageReceiverInterpreterState, walk_stops_at_last). A zero length keeps its
    /// meaning from the submessage-header theory (an empty body, the walk goes on).
    bool last = false;
};

/// The interpreter state a user submessage is delivered with (theory MessageReceiverInterpreterState,
/// RxState): source version / vendor / prefix, destination prefix, both reply locator lists and the
/// timestamp, as the INFO_* submessages before it left them.
struct ReceiverState {
    ProtocolVersion_t sourceVersion;
    VendorId_t sourceVendorId;
    GuidPrefix_t sourceGuidPrefix;
    GuidPrefix_t destGuidPrefix;
    LocatorList_t unicastReplyLocatorList;
    LocatorList_t multicastReplyLocatorList;
    bool haveTimestamp = false;
    Time_t timestamp = TIME_INVALID;
};

/// True for the submessages routed to an endpoint: DATA, HEARTBEAT, GAP and ACKNACK (theory Body.user).
constexpr bool isUserSubmessage(SubmessageHandler h) {
    return h == SubmessageHandler::Data || h == SubmessageHandler::Heartbeat || h == SubmessageHandler::Gap ||
           h == SubmessageHandler::AckNack;
}

/// One delivery (theory Delivery): the user submessage's kind, its position in dispatched(), and the
/// interpreter state current when it was reached.
struct SubmessageDelivery {
    SubmessageHandler kind = SubmessageHandler::Data;
    size_t index = 0;
    ReceiverState state;
};

/// forMe: a delivery is for this participant exactly when its destination prefix is this participant's.
inline bool deliveredForMe(const GuidPrefix_t& me, const SubmessageDelivery& d) { return d.state.destGuidPrefix == me; }

/// Interprets one received RTPS message. Per-message state: source/destination prefixes,
/// unicast and multicast reply locator lists (separate), and a timestamp that only counts while
/// haveTimestamp is set.
class MessageReceiver {
public:
    MessageReceiver();
    virtual ~MessageReceiver();

    /// reset (theory RtpsMessageReceiver § Receiver state and reset): both versions 2.1, vendor
    /// {0,0}, both prefixes 12 zero octets, no timestamp (TIME_INVALID), and each reply locator
    /// list exactly one default UDPv4 locator. The prior state is ignored, so reset is idempotent.
    void reset();

    /// The interpreter state a message for participant `me` starts from (theory
    /// MessageReceiverInterpreterState, RxState.reset me): unknown source prefix, `me` as destination,
    /// both reply locator lists empty, no timestamp. It depends on `me` alone, never on earlier state.
    static ReceiverState initialState(const GuidPrefix_t& me);

    /// beginMsg: a message shorter than 20 octets is rejected (TooShort) before anything changes.
    /// Otherwise reset(), destGuidPrefix := participant, unicast reply locator 0 := sender address,
    /// then the header is read and becomes the source state. Returns false on rejection; the
    /// reason is lastError(). The length is a C `short` taken mod 65536.
    bool processMsg(const GuidPrefix_t& participantguidprefix, const octet* address, const octet* data,
                    short length);

    // Read-only views of the private state, for the transport layer and tests.
    const CDRMessage_t& message() const { return msg; }
    const ProtocolVersion_t& getSourceVersion() const { return sourceVersion; }
    const ProtocolVersion_t& getDestVersion() const { return destVersion; }
    const VendorId_t& getSourceVendorId() const { return sourceVendorId; }
    const GuidPrefix_t& getSourceGuidPrefix() const { return sourceGuidPrefix; }
    const GuidPrefix_t& getDestGuidPrefix() const { return destGuidPrefix; }
    /// True once an admitted message bound the participant's prefix; reset() clears it.
    bool hasDestGuidPrefix() const { return haveDestGuidPrefix; }
    const LocatorList_t& getUnicastReplyLocatorList() const { return unicastReplyLocatorList; }
    const LocatorList_t& getMulticastReplyLocatorList() const { return multicastReplyLocatorList; }
    ReceiverError lastError() const { return lastErr; }
    /// The submessages of the last processed message, in order, with dispatch's decision.
    const std::vector<DispatchedSubmessage>& dispatched() const { return dispatchedList; }
    /// The user submessages of the last processed message, each with the state it was delivered with.
    const std::vector<SubmessageDelivery>& deliveries() const { return deliveryList; }
    /// A snapshot of the interpreter state as it stands now.
    ReceiverState currentState() const;
    bool getHaveTimestamp() const { return haveTimestamp; }
    /// The timestamp, or TIME_INVALID when haveTimestamp is clear.
    Time_t getTimestamp() const { return haveTimestamp ? timestamp : TIME_INVALID; }

    // ---- Deserialization primitives (CdrMessageReader). The read position is msg->w_pos.
    // Bounded reads fail (false, position unchanged) when pos + n >= max_size: with this
    // non-strict bound the final n octets of a message are never readable.
    /// Copies n octets from pos, without a bound check and without advancing (0 past the bytes held).
    bool readData(CDRMessage_t* msg, octet* o, uint32_t length);
    /// The same octets as readData, in reverse order.
    bool readDataReversed(CDRMessage_t* msg, octet* o, uint32_t length);
    /// Reads one octet; advances 1.
    bool readOctet(CDRMessage_t* msg, octet* o);
    /// Reads 16 bits in the message's byte order; advances 2.
    bool readInt16(CDRMessage_t* msg, int16_t* i16);
    /// Reads 32 bits in the message's byte order; advances 4.
    bool readInt32(CDRMessage_t* msg, int32_t* lo);
    /// Reads the same 32-bit pattern as readInt32, unsigned; advances 4.
    bool readUInt32(CDRMessage_t* msg, uint32_t* ulo);
    /// Copies four entity octets verbatim (no byte order); advances 4.
    bool readEntityId(CDRMessage_t* msg, EntityId_t* id);
    /// Checks 8 octets, then reads high (int32) and low (uint32); advances 8.
    bool readSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn);
    /// Reads parameters up to PID_SENTINEL, appending them in order; false if a read fails.
    bool readParameterList(CDRMessage_t* msg, std::vector<Parameter_t>* plist);

private:
    CDRMessage_t msg;
    ProtocolVersion_t sourceVersion;
    ProtocolVersion_t destVersion;
    VendorId_t sourceVendorId;
    GuidPrefix_t sourceGuidPrefix;   // 12 octets
    GuidPrefix_t destGuidPrefix;     // 12 octets; meaningful only while haveDestGuidPrefix
    bool haveDestGuidPrefix;
    GuidPrefix_t participantGuidPrefix;  // the receiving participant, what an unknown INFO_DST prefix means
    LocatorList_t unicastReplyLocatorList;
    LocatorList_t multicastReplyLocatorList;
    /// True once an INFO_REPLY of the current message replaced the reply locator lists. Until then the
    /// interpreter state a submessage is delivered with has empty reply lists (RxState.reset me).
    bool haveReplyLocators = false;
    bool haveTimestamp;
    Time_t timestamp;
    ReceiverError lastErr = ReceiverError::None;
    std::vector<DispatchedSubmessage> dispatchedList;
    std::vector<SubmessageDelivery> deliveryList;

    /// Reads the RTPS header at the start of msg into H (readRtpsHeader with destVersion.major);
    /// on success the read position moves past the 20 header octets.
    bool extractHeader(CDRMessage_t* msg, Header_t* H);

    /// The per-submessage state transitions of the handlers (MessageReceiver.lean, Source semantics):
    /// INFO_DST sets destGuidPrefix (12 octets); INFO_SRC sets sourceVersion, sourceVendorId and
    /// sourceGuidPrefix (4 unused + 2 + 2 + 12 octets); INFO_TS sets haveTimestamp and reads the 8-octet
    /// timestamp, or clears haveTimestamp when the INV flag (bit 1) is set; INFO_REPLY fills the unicast
    /// reply list and, with the multicast flag (bit 1), the multicast list. A body shorter than its
    /// payload leaves the state untouched. Every handler's cursor advance is the header's length.
    void applySubmessage(const DispatchedSubmessage& d);

    friend struct MessageReceiverTestAccess;
};

}  // namespace rtps
}  // namespace moonds

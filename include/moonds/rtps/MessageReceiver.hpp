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

constexpr GuidPrefix_t GUIDPREFIX_UNKNOWN{};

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

    /// Takes one received message. The length is a C `short`: a length above 32767 wraps negative.
    void processMsg(const GuidPrefix_t& participantguidprefix, const octet* address, const octet* data,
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
    LocatorList_t unicastReplyLocatorList;
    LocatorList_t multicastReplyLocatorList;
    bool haveTimestamp;
    Time_t timestamp;

    /// Reads the RTPS header from msg into H; H is written only when this returns true.
    bool extractHeader(CDRMessage_t* msg, Header_t* H);

    friend struct MessageReceiverTestAccess;
};

}  // namespace rtps
}  // namespace moonds

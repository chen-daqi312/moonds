// moonds — CDR message buffer and creator (clean-room; behaviour from .einsteinOS/theory.md, CdrMessageBuffer).
// The RTPS types include precedes the include guard (CdrMessageCreatorInterface).
#include "moonds/rtps/rtps_messages.hpp"

#ifndef CDRMESSAGECREATOR_H_
#define CDRMESSAGECREATOR_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace moonds {
namespace rtps {

/// Default capacity of a CDRMessage_t (RtpsMessageTypes / CdrMessageBuffer: 2048).
constexpr uint32_t RTPSMESSAGE_MAX_SIZE = 2048;

/// A uint16 field store keeps the value modulo 65536 (RtpsMessageTypes: storeU16).
constexpr uint16_t storeU16(uint32_t n) { return static_cast<uint16_t>(n % 65536u); }
static_assert(storeU16(RTPSMESSAGE_MAX_SIZE) == RTPSMESSAGE_MAX_SIZE, "max size fits a uint16 field");

/// A growing byte buffer with a write position, a capacity and a byte order.
/// Each message owns its bytes: copying, changing or destroying one never touches another.
struct CDRMessage_t {
    std::vector<octet> buffer;            // the bytes written so far (buffer.size() == w_pos)
    // pos and max_size are uint16 fields: values are stored modulo 65536.
    uint16_t w_pos = 0;                   // current write position
    uint16_t max_size = storeU16(RTPSMESSAGE_MAX_SIZE);
    // length is a uint16 field too; the reference leaves it uninitialised, moonds starts it at 0.
    uint16_t length = 0;
    Endianness_t msg_endian = BIGEND;

    CDRMessage_t() = default;
    explicit CDRMessage_t(uint32_t size) : max_size(storeU16(size)) { buffer.reserve(max_size); }
    ~CDRMessage_t() { release(); }

    /// Number of frees the destructor performs now: 1 with a buffer, 0 without.
    int dtorFrees() const { return hasBuffer() ? 1 : 0; }
    /// A fresh message has no buffer (no storage allocated).
    bool hasBuffer() const { return buffer.capacity() != 0; }
    /// The destructor's step: frees the buffer only when there is one; otherwise nothing happens.
    /// Afterwards no buffer remains, so a second release changes nothing (no double free).
    void release() {
        if (hasBuffer()) std::vector<octet>().swap(buffer);
    }
};

/// Appends primitive values, RTPS fields and whole messages to a CDRMessage_t.
/// Every add* returns true exactly when the write fits in max_size; on false nothing is written.
class CDRMessageCreator {
public:
    /// The submessage implementations that complete the creator, in the order they follow it
    /// (CdrMessageCreatorImpl: trailingIncludes): Data first, Gap last. Each is src/rtps/<name>.cpp.
    static std::array<const char*, 4> submessageImplementations() {
        return {{"DataMsg", "HeartbeatMsg", "AckNackMsg", "GapMsg"}};
    }
    /// Holds no state of its own: every operation is static.
    CDRMessageCreator();
    /// Releases nothing: there is nothing owned.
    virtual ~CDRMessageCreator();
    // buffer lifecycle
    static bool initCDRMsg(CDRMessage_t* msg, uint32_t size);
    static bool initCDRMsg(CDRMessage_t* msg);
    static bool appendMsg(CDRMessage_t* first, const CDRMessage_t* second);

    // raw data
    static bool addData(CDRMessage_t* msg, const octet* data, uint32_t length);
    static bool addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length);

    // primitives, in the message's byte order
    static bool addOctet(CDRMessage_t* msg, octet o);
    static bool addUshort(CDRMessage_t* msg, uint16_t us);
    static bool addLong(CDRMessage_t* msg, int32_t l);       // CDR long: 4 bytes
    static bool addULong(CDRMessage_t* msg, uint32_t ul);    // CDR unsigned long: 4 bytes
    static bool addLongLong(CDRMessage_t* msg, int64_t ll);  // 8 bytes
    // CdrMessageWriter names: multi-octet integers in the message byte order (big and little
    // layouts are reverses of each other); same bytes as addUshort / addLong / addULong / addLongLong.
    static bool addUInt16(CDRMessage_t* msg, uint16_t us);
    static bool addInt32(CDRMessage_t* msg, int32_t l);
    static bool addUInt32(CDRMessage_t* msg, uint32_t ul);
    static bool addInt64(CDRMessage_t* msg, int64_t ll);

    // RTPS fields
    static bool addEntityId(CDRMessage_t* msg, const EntityId_t* id);
    static bool addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn);
    static bool addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns);
    static bool addParameter(CDRMessage_t* msg, const Parameter_t* param);

    // headers
    static bool createHeader(CDRMessage_t* msg, const Header_t* h);
    static bool createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* sh, uint16_t length);

    // ACKNACK
    static bool createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* SubM);
    static bool createMessageAcknack(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgAcknack_t* SubM);
    /// One pass of the acknack flag loop: bit 0 and BIGEND when endiannessFlag (LITTLEEND otherwise),
    /// bit 1 when finalFlag. Idempotent: one pass gives the same as eight.
    static void acknackFlagStep(SubmsgAcknack_t* SubM, Endianness_t* tmpEndian);
    /// AckNackSubmessage, sentences 1-2: readerId (4) ++ writerId (4) ++ readerSNState (base 8 ++ tail)
    /// ++ count (int32, 4) into `body`, a fresh BIGEND buffer, before any flag is examined.
    static bool serializeAcknackBody(CDRMessage_t* body, const SubmsgAcknack_t* SubM);
    /// AckNackSubmessage, sentences 3-4: the flags are reset to 0 (prior flags ignored), the flag loop
    /// runs 8 times; returns the declared msg_endian (BIGEND when endiannessFlag, else LITTLEEND).
    static Endianness_t computeAcknackFlags(SubmsgAcknack_t* SubM);

    // DATA
    static bool createSubmessageData(CDRMessage_t* msg, SubmsgData_t* SubM);
    static bool createMessageData(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgData_t* SubM);

    // HEARTBEAT
    static bool createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* SubM);
    static bool createMessageHeartbeat(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgHeartbeat_t* SubM);
    /// One pass of the heartbeat flag loop: bit 0 and BIGEND when endiannessFlag (LITTLEEND otherwise),
    /// bit 1 when finalFlag, bit 2 when livelinessFlag. Idempotent: one pass gives the same as eight.
    static void heartbeatFlagStep(SubmsgHeartbeat_t* SubM, Endianness_t* tmpEndian);
    /// HeartbeatSubmessage, sentences 1-2: readerId (4) ++ writerId (4) ++ firstSN (8) ++ lastSN (8) ++
    /// count (int32, 4), always 28 octets, into `body`, a fresh BIGEND buffer, before any flag is examined.
    static bool serializeHeartbeatBody(CDRMessage_t* body, const SubmsgHeartbeat_t* SubM);
    /// HeartbeatSubmessage, sentences 3-4: flags reset to 0, the flag loop runs 8 times (BIT(0..2) only);
    /// returns the declared msg_endian (BIGEND when endiannessFlag, else LITTLEEND).
    static Endianness_t computeHeartbeatFlags(SubmsgHeartbeat_t* SubM);

    // GAP
    static bool createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* SubM);
    static bool createMessageGap(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgGap_t* SubM);
    /// One pass of the gap flag loop: bit 0 and BIGEND when endiannessFlag (LITTLEEND otherwise).
    /// No other flag bit exists. Idempotent: one pass gives the same as eight.
    static void gapFlagStep(SubmsgGap_t* SubM, Endianness_t* tmpEndian);
};

}  // namespace rtps
}  // namespace moonds

// The class is reachable as eprosima::rtps::CDRMessageCreator (CdrMessageCreatorInterface: class_namespace).
namespace eprosima {
namespace rtps = ::moonds::rtps;
}  // namespace eprosima

#endif  // CDRMESSAGECREATOR_H_

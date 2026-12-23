// moonds — RTPS message records (clean-room; behaviour from .einsteinOS/theory.md, RtpsMessageTypes).
#pragma once
#include <array>
#include <cstdint>
#include <vector>

namespace moonds {
namespace rtps {

using octet = uint8_t;

/// Byte order of a CDR message. In moonds, a set endianness flag means BIGEND.
enum Endianness_t : octet { LITTLEEND = 0, BIGEND = 1 };

/// The host's byte order: a payload already in this order is copied as is.
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
constexpr Endianness_t DEFAULT_ENDIAN = BIGEND;
#else
constexpr Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#endif

/// octetsToInlineQos of a DATA submessage: the bytes from after this field to the inline QoS
/// (readerId 4 + writerId 4 + writerSN 8).
constexpr uint16_t RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG = 16;
/// HEARTBEAT body: readerId(4) + writerId(4) + firstSN(8) + lastSN(8) + count(4).
constexpr uint16_t RTPSMESSAGE_HEARTBEAT_BODY_SIZE = 4 + 4 + 8 + 8 + 4;
static_assert(RTPSMESSAGE_HEARTBEAT_BODY_SIZE == 28, "HEARTBEAT body is 28 octets");
/// Parameter id that closes a parameter list.
constexpr uint16_t PID_SENTINEL = 0x0001;

struct ProtocolVersion_t { octet major = 2; octet minor = 1; };
struct VendorId_t { std::array<octet, 2> v{{0, 0}}; };

constexpr ProtocolVersion_t PROTOCOLVERSION{2, 1};
constexpr VendorId_t VENDORID_UNKNOWN{};

struct GuidPrefix_t { std::array<octet, 12> value{}; };

/// Three key octets and a kind octet; written raw, in order, in either byte order.
struct EntityId_t {
    std::array<octet, 4> value{};
    EntityId_t() = default;
    EntityId_t(octet k0, octet k1, octet k2, octet kind) : value{{k0, k1, k2, kind}} {}
};

/// Signed high word then unsigned low word.
struct SequenceNumber_t {
    int32_t high = 0;
    uint32_t low = 0;
};

/// Bitmap base, number of bits, and 32-bit bitmap words.
struct SequenceNumberSet_t {
    SequenceNumber_t base;
    uint32_t numBits = 0;
    std::vector<uint32_t> bitmap;
};

/// Parameter id and value octets (length is the value's length).
struct Parameter_t {
    uint16_t pid = 0;
    std::vector<octet> value;
};

/// RTPS header: "RTPS", version, vendor, GUID prefix.
struct Header_t {
    ProtocolVersion_t version;
    VendorId_t vendorId;
    GuidPrefix_t guidPrefix;
    Header_t() : version(PROTOCOLVERSION), vendorId(VENDORID_UNKNOWN) {}
};

/// Submessage kinds and their one-octet wire codes.
enum SubmessageKind : octet {
    PAD = 0x01,
    ACKNACK = 0x06,
    HEARTBEAT = 0x07,
    GAP = 0x08,
    INFO_TS = 0x09,
    INFO_SRC = 0x0c,
    INFO_REPLY_IP4 = 0x0d,
    INFO_DST = 0x0e,
    INFO_REPLY = 0x0f,
    NACK_FRAG = 0x12,
    HEARTBEAT_FRAG = 0x13,
    DATA = 0x15,
    DATA_FRAG = 0x16
};

/// Submessage header: kind, 16-bit length, eight flags (flag i is bit i of the flags octet).
struct SubmessageHeader_t {
    octet submessageId = PAD;
    uint16_t submessageLength = 0;
    bool flags[8] = {false, false, false, false, false, false, false, false};
    octet flagsOctet() const {
        octet o = 0;
        for (int i = 0; i < 8; ++i) if (flags[i]) o |= static_cast<octet>(1u << i);
        return o;
    }
};

struct SubmsgData_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true, inlineQosFlag = false, dataFlag = false, keyFlag = false;
    EntityId_t readerId, writerId;
    SequenceNumber_t writerSN;
    std::vector<Parameter_t> inlineQos;
    std::vector<octet> serializedPayload;
    SubmsgData_t() { SubmessageHeader.submessageId = DATA; }
};

struct SubmsgHeartbeat_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true, finalFlag = false, livelinessFlag = false;
    EntityId_t readerId, writerId;
    SequenceNumber_t firstSN, lastSN;
    int32_t count = 0;
    SubmsgHeartbeat_t() { SubmessageHeader.submessageId = HEARTBEAT; }
};

struct SubmsgAcknack_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true, finalFlag = false;
    EntityId_t readerId, writerId;
    SequenceNumberSet_t readerSNState;
    int32_t count = 0;
    SubmsgAcknack_t() { SubmessageHeader.submessageId = ACKNACK; }
};

struct SubmsgGap_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true;
    EntityId_t readerId, writerId;
    SequenceNumber_t gapStart;
    SequenceNumberSet_t gapList;
    SubmsgGap_t() { SubmessageHeader.submessageId = GAP; }
};

}  // namespace rtps
}  // namespace moonds

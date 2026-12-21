// moonds — RTPS message-structure types.
// Mirrors include/eprosimartps/rtps_messages.h from the eProsima reference.
// All integer values follow DDSI-RTPS 2.x (Table 8.15).
#pragma once

#include <array>
#include <cstdint>
#include <vector>

namespace moonds {
namespace rtps {

// SubmessageKind: identifies the type of an RTPS submessage (8-bit wire id).
// Values from DDSI-RTPS 2.x Table 8.15; PAD=0x01 … DATA_FRAG=0x16.
// All ids are distinct, non-zero and fit in one octet.
enum SubmessageKind : std::uint8_t {
    PAD              = 0x01,
    ACKNACK          = 0x06,
    HEARTBEAT        = 0x07,
    GAP              = 0x08,
    INFO_TS          = 0x09,
    INFO_SRC         = 0x0C,
    INFO_REPLY_IP4   = 0x0D,
    INFO_DST         = 0x0E,
    INFO_REPLY       = 0x0F,
    NACK_FRAG        = 0x12,
    HEARTBEAT_FRAG   = 0x13,
    DATA             = 0x15,
    DATA_FRAG        = 0x16,
};

// ProtocolVersion_t: major.minor (2.1 for RTPS 2.x).
struct ProtocolVersion_t {
    std::uint8_t major = 2;
    std::uint8_t minor = 1;
};

// Header_t: 20-octet RTPS message header.
// Wire layout: "RTPS" (4) + version (2) + vendorId (2) + guidPrefix (12).
struct Header_t {
    ProtocolVersion_t version;
    std::array<std::uint8_t, 2>  vendorId{};
    std::array<std::uint8_t, 12> guidPrefix{};
};

// EntityId_t: three-octet key + one-octet kind.
struct EntityId_t {
    std::array<std::uint8_t, 3> entityKey{};
    std::uint8_t entityKind = 0;
};

// SequenceNumber_t: RTPS 64-bit sequence number (high 32 | low 32).
struct SequenceNumber_t {
    std::int32_t  high = 0;
    std::uint32_t low  = 0;
    std::int64_t to64long() const {
        return static_cast<std::int64_t>(high) * 4294967296LL +
               static_cast<std::int64_t>(low);
    }
};

// SequenceNumberSet_t: bitmap-set of sequence numbers; only base reaches the wire.
struct SequenceNumberSet_t {
    SequenceNumber_t base;
    std::vector<bool> bitmap;  // members; not written by addSequenceNumberSet
};

// Parameter_t: inline-QoS parameter (id + value bytes).
struct Parameter_t {
    std::uint16_t parameterId = 0;
    std::vector<std::uint8_t> value;  // length on wire = value.size()
};

// SubmessageFlags: flags[i] corresponds to bit i of the flags octet.
using SubmessageFlags = std::array<bool, 8>;

// SubmsgAcknack_t: RTPS ACKNACK submessage fields.
// flags[0] selects body byte-order on input; endiannessFlag / finalFlag are
// the outgoing E / F bits (placed at bits 7 / 6 of the flags octet).
struct SubmsgAcknack_t {
    std::uint8_t   submessageId  = ACKNACK;
    SubmessageFlags flags{};
    bool           endiannessFlag = false;
    bool           finalFlag      = false;
    EntityId_t       readerId;
    EntityId_t       writerId;
    SequenceNumberSet_t readerSNState;
    std::int32_t   count         = 0;
};

// SubmsgData_t: RTPS DATA submessage fields.
// flags[0] selects body byte-order; flags[1] gates inline QoS;
// flags[2]||flags[3] gate the serialized payload.
// The outgoing flags octet carries E(7)/Q(6)/D(5)/K(4); bits 0..3 are cleared.
struct SubmsgData_t {
    std::uint8_t   submessageId   = DATA;
    SubmessageFlags flags{};
    bool           endiannessFlag = false;
    bool           inlineQosFlag  = false;
    bool           dataFlag       = false;
    bool           keyFlag        = false;
    EntityId_t       readerId;
    EntityId_t       writerId;
    SequenceNumber_t writerSN;
    std::vector<Parameter_t>     inlineQos;
    std::vector<std::uint8_t>    serializedPayload;
};

// SubmessageHeader_t: 4-octet submessage header.
// Wire layout: submessageId (1) + flags octet (1) + submessageLength (2).
struct SubmessageHeader_t {
    std::uint8_t   submessageId     = 0;
    SubmessageFlags flags{};
    std::uint16_t  submessageLength = 0;
};

// SubmsgGap_t: RTPS GAP submessage fields.
// flags[0] selects body byte-order on input; endiannessFlag is the outgoing
// E bit (bit 7); bits 0..6 are cleared.
// Only gapList.base reaches the wire (bitmap never serialized).
struct SubmsgGap_t {
    std::uint8_t   submessageId   = GAP;
    SubmessageFlags flags{};
    bool           endiannessFlag = false;
    EntityId_t       readerId;
    EntityId_t       writerId;
    SequenceNumber_t gapStart;
    SequenceNumberSet_t gapList;
};

// SubmsgHeartbeat_t: RTPS HEARTBEAT submessage fields.
// flags[0] selects body byte-order on input; outgoing flags: E(7)/F(6)/L(5);
// bits 0..4 are cleared.
struct SubmsgHeartbeat_t {
    std::uint8_t   submessageId   = HEARTBEAT;
    SubmessageFlags flags{};
    bool           endiannessFlag  = false;
    bool           finalFlag       = false;
    bool           livelinessFlag  = false;
    EntityId_t       readerId;
    EntityId_t       writerId;
    SequenceNumber_t firstSN;
    SequenceNumber_t lastSN;
    std::int32_t   count          = 0;
};

}  // namespace rtps
}  // namespace moonds

// moonds — CDR message buffer and RTPS message creator.
// Octet-level writers used to build outgoing RTPS messages (DDSI-RTPS 2.x,
// 9.4): bounded append, endian-aware primitives, the 20-octet message header
// and the 4-octet submessage header.
#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <vector>

namespace moonds {
namespace rtps {

// Endianness_t: BIGEND = 0x0, LITTLEEND = 0x1.
enum Endianness_t : std::uint8_t { BIGEND = 0x0, LITTLEEND = 0x1 };

// Endianness of the host: LITTLEEND unless the host is big-endian.
extern const Endianness_t DEFAULT_ENDIAN;

constexpr std::uint32_t RTPSMESSAGE_MAX_SIZE = 2048;
constexpr std::uint32_t RTPSMESSAGE_HEADER_SIZE = 20;
constexpr std::uint32_t RTPSMESSAGE_SUBMESSAGEHEADER_SIZE = 4;
constexpr int ERR_CDRMESSAGE_BUFFER_FULL = 101;
constexpr std::uint16_t PID_SENTINEL = 1;
constexpr std::uint8_t ACKNACK = 0x06;
constexpr std::uint8_t DATA = 0x15;
constexpr std::uint8_t GAP = 0x08;
constexpr std::uint8_t HEARTBEAT = 0x07;
// RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG: octets from after this field to
// the inline QoS (readerId 4 + writerId 4 + writerSN 8).
constexpr std::uint16_t RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG = 16;
// Fixed DATA body before the inline QoS: extraFlags 2 + octetsToInlineQos 2 + 16.
constexpr std::uint32_t RTPSMESSAGE_DATA_EXTRA_INLINEQOS_SIZE = 20;

// Thrown by the writers when an append would pass max_size.
class CDRMessageError : public std::exception {
public:
    explicit CDRMessageError(int code) : code_(code) {}
    int code() const { return code_; }
    const char* what() const noexcept override { return "CDR message buffer full"; }

private:
    int code_;
};

// CDRMessage_t: buffer[0, w_pos) holds the written octets; at most max_size
// octets fit; msg_endian is the byte order the integer writers use.
struct CDRMessage_t {
    CDRMessage_t() = default;
    CDRMessage_t(const CDRMessage_t&) = delete;
    CDRMessage_t& operator=(const CDRMessage_t&) = delete;
    CDRMessage_t(CDRMessage_t&&) = default;
    CDRMessage_t& operator=(CDRMessage_t&&) = default;

    std::vector<std::uint8_t> buffer;  // empty until initCDRMsg allocates
    std::uint32_t w_pos = 0;
    std::uint32_t max_size = RTPSMESSAGE_MAX_SIZE;
    Endianness_t msg_endian = BIGEND;
};

struct EntityId_t {
    std::array<std::uint8_t, 3> entityKey{};
    std::uint8_t entityKind = 0;
};

struct SequenceNumber_t {
    std::int32_t high = 0;
    std::uint32_t low = 0;
    std::int64_t to64long() const {
        return static_cast<std::int64_t>(high) * 4294967296LL + static_cast<std::int64_t>(low);
    }
};

struct SequenceNumberSet_t {
    SequenceNumber_t base;
    std::vector<bool> bitmap;  // members; not written by addSequenceNumberSet
};

struct Parameter_t {
    std::uint16_t parameterId = 0;
    std::vector<std::uint8_t> value;  // length on the wire is value.size()
};

struct ProtocolVersion_t {
    std::uint8_t major = 2;
    std::uint8_t minor = 1;
};

struct Header_t {
    ProtocolVersion_t version;
    std::array<std::uint8_t, 2> vendorId{};
    std::array<std::uint8_t, 12> guidPrefix{};
};

using SubmessageFlags = std::array<bool, 8>;  // flags[i] contributes BIT(i)

struct SubmessageHeader_t {
    std::uint8_t submessageId = 0;
    SubmessageFlags flags{};
    std::uint16_t submessageLength = 0;
};

struct SubmsgAcknack_t {
    std::uint8_t submessageId = ACKNACK;
    SubmessageFlags flags{};  // flags[0] selects the body endianness on input
    bool endiannessFlag = false;
    bool finalFlag = false;
    EntityId_t readerId;
    EntityId_t writerId;
    SequenceNumberSet_t readerSNState;
    std::int32_t count = 0;
};

// SubmsgData_t: flags[0] selects the body endianness, flags[1] gates the
// inline QoS and flags[2] || flags[3] gate the payload on input; the
// bool fields set the outgoing flags octet.
struct SubmsgData_t {
    std::uint8_t submessageId = DATA;
    SubmessageFlags flags{};
    bool endiannessFlag = false;
    bool inlineQosFlag = false;
    bool dataFlag = false;
    bool keyFlag = false;
    EntityId_t readerId;
    EntityId_t writerId;
    SequenceNumber_t writerSN;
    std::vector<Parameter_t> inlineQos;
    std::vector<std::uint8_t> serializedPayload;
};

// SubmsgGap_t: flags[0] selects the body endianness on input.
struct SubmsgGap_t {
    std::uint8_t submessageId = GAP;
    SubmessageFlags flags{};
    bool endiannessFlag = false;
    EntityId_t readerId;
    EntityId_t writerId;
    SequenceNumber_t gapStart;
    SequenceNumberSet_t gapList;  // only gapList.base reaches the wire
};

// SubmsgHeartbeat_t: flags[0] selects the body endianness on input.
struct SubmsgHeartbeat_t {
    std::uint8_t submessageId = HEARTBEAT;
    SubmessageFlags flags{};
    bool endiannessFlag = false;
    bool finalFlag = false;
    bool livelinessFlag = false;
    EntityId_t readerId;
    EntityId_t writerId;
    SequenceNumber_t firstSN;
    SequenceNumber_t lastSN;
    std::int32_t count = 0;
};

class CDRMessageCreator {
public:
    CDRMessageCreator();
    ~CDRMessageCreator();

    // Storage lifecycle.
    bool initCDRMsg(CDRMessage_t* msg, std::uint32_t size = RTPSMESSAGE_MAX_SIZE);
    bool appendMsg(CDRMessage_t* first, const CDRMessage_t* second);

    // Bounded octet writers; throw CDRMessageError(ERR_CDRMESSAGE_BUFFER_FULL).
    bool addData(CDRMessage_t* msg, const std::uint8_t* data, std::uint32_t length);
    bool addDataReversed(CDRMessage_t* msg, const std::uint8_t* data, std::uint32_t length);
    bool addOctet(CDRMessage_t* msg, std::uint8_t octet);
    bool addUshort(CDRMessage_t* msg, std::uint16_t value);
    bool addLong(CDRMessage_t* msg, std::int32_t value);
    bool addULong(CDRMessage_t* msg, std::uint32_t value);
    bool addLongLong(CDRMessage_t* msg, std::int64_t value);
    bool addEntityId(CDRMessage_t* msg, const EntityId_t* id);
    bool addParameter(CDRMessage_t* msg, const Parameter_t* param);
    bool addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn);
    bool addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns);

    // Message and submessage headers.
    bool createHeader(CDRMessage_t* msg, const Header_t* header);
    bool createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* header,
                                std::uint16_t submsgsize);

    // ACKNACK submessage and the complete one-submessage message.
    bool createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* submsg);
    bool createMessageAcknack(CDRMessage_t* msg, const std::array<std::uint8_t, 12>& guidprefix,
                              SubmsgAcknack_t* submsg);

    // DATA submessage and the complete one-submessage message.
    bool createSubmessageData(CDRMessage_t* msg, SubmsgData_t* submsg);
    bool createMessageData(CDRMessage_t* msg, const std::array<std::uint8_t, 12>& guidprefix,
                           SubmsgData_t* submsg);

    // GAP submessage and the complete one-submessage message.
    bool createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* submsg);
    bool createMessageGap(CDRMessage_t* msg, const std::array<std::uint8_t, 12>& guidprefix,
                          SubmsgGap_t* submsg);

    // HEARTBEAT submessage and the complete one-submessage message.
    bool createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* submsg);
    bool createMessageHeartbeat(CDRMessage_t* msg, const std::array<std::uint8_t, 12>& guidprefix,
                                SubmsgHeartbeat_t* submsg);

private:
    // msg := 4-octet header (id, flags, body length in body->msg_endian) ++ body.
    bool assembleSubmessage(CDRMessage_t* msg, std::uint8_t submessageId,
                            const SubmessageFlags& flags, const CDRMessage_t* body);
    // msg := 20-octet header (version 2.1, caller's prefix) ++ submessage.
    bool assembleMessage(CDRMessage_t* msg, const std::array<std::uint8_t, 12>& guidprefix,
                         const CDRMessage_t* submessage);
    bool addNative(CDRMessage_t* msg, const void* value, std::uint32_t length);
};

// flags octet: OR of BIT(i) over set flags, i in [0, 8).
std::uint8_t flagsOctet(const SubmessageFlags& flags);

}  // namespace rtps
}  // namespace moonds


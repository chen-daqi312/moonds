// moonds — CDR message buffer and RTPS message creator.
// Octet-level writers used to build outgoing RTPS messages (DDSI-RTPS 2.x,
// 9.4): bounded append, endian-aware primitives, the 20-octet message header
// and the 4-octet submessage header.
#pragma once

#include "moonds/rtps/rtps_messages.hpp"
#include "moonds/rtps/rtps_error_codes.hpp"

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
// ERR_CDRMESSAGE_BUFFER_FULL = 101 is defined as a macro in rtps_error_codes.hpp.
constexpr std::uint16_t PID_SENTINEL = 1;
// ACKNACK / DATA / GAP / HEARTBEAT values come from SubmessageKind in rtps_messages.hpp.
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

// All message-structure types (EntityId_t, SequenceNumber_t, SequenceNumberSet_t,
// Parameter_t, ProtocolVersion_t, Header_t, SubmessageFlags, SubmessageHeader_t,
// SubmsgAcknack_t, SubmsgData_t, SubmsgGap_t, SubmsgHeartbeat_t) are defined in
// rtps_messages.hpp which is included above.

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


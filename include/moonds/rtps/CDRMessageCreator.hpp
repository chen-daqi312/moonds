// moonds — CDR message buffer and creator (clean-room; behaviour from .einsteinOS/theory.md, CdrMessageBuffer).
#pragma once
#include <cstddef>
#include <cstdint>
#include <vector>

#include "moonds/rtps/rtps_messages.hpp"

namespace moonds {
namespace rtps {

constexpr uint32_t RTPSMESSAGE_MAX_SIZE = 65500;

/// A growing byte buffer with a write position, a capacity and a byte order.
/// Each message owns its bytes: copying, changing or destroying one never touches another.
struct CDRMessage_t {
    std::vector<octet> buffer;            // the bytes written so far (buffer.size() == w_pos)
    uint32_t w_pos = 0;                   // current write position
    uint32_t max_size = RTPSMESSAGE_MAX_SIZE;
    Endianness_t msg_endian = BIGEND;

    CDRMessage_t() = default;
    explicit CDRMessage_t(uint32_t size) : max_size(size) { buffer.reserve(size); }
    ~CDRMessage_t() = default;
};

/// Appends primitive values, RTPS fields and whole messages to a CDRMessage_t.
/// Every add* returns true exactly when the write fits in max_size; on false nothing is written.
class CDRMessageCreator {
public:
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

    // DATA
    static bool createSubmessageData(CDRMessage_t* msg, SubmsgData_t* SubM);
    static bool createMessageData(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgData_t* SubM);

    // HEARTBEAT
    static bool createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* SubM);
    static bool createMessageHeartbeat(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgHeartbeat_t* SubM);

    // GAP
    static bool createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* SubM);
    static bool createMessageGap(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgGap_t* SubM);
};

}  // namespace rtps
}  // namespace moonds

// moonds — HEARTBEAT submessage encoder (DDSI-RTPS 2.x, 9.4.5.7).
// Each statement of the HeartbeatSubmessageEncoder theory (HB1..HB11) is
// marked where it is implemented.
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* submsg) {
    // HB1 / HB2: BIGEND body when the incoming flags[0] is set, LITTLEEND otherwise.
    const Endianness_t endian = submsg->flags[0] ? BIGEND : LITTLEEND;

    // HB10: the body lives on the stack; nothing is leaked.
    CDRMessage_t body;
    body.msg_endian = endian;
    try {
        initCDRMsg(&body, RTPSMESSAGE_MAX_SIZE);
        // HB3: readerId, writerId, firstSN, lastSN, count in that order.
        addEntityId(&body, &submsg->readerId);
        addEntityId(&body, &submsg->writerId);
        addSequenceNumber(&body, &submsg->firstSN);
        addSequenceNumber(&body, &submsg->lastSN);
        addLong(&body, submsg->count);
        // HB4: 4 + 4 + 8 + 8 + 4 = 28 octets.
    } catch (const CDRMessageError&) {
        return false;
    }

    // HB5: flags octet 0x80 E + 0x40 F + 0x20 L. HB6: flags[0..4] cleared after the call.
    submsg->flags = SubmessageFlags{};
    submsg->flags[5] = submsg->livelinessFlag;
    submsg->flags[6] = submsg->finalFlag;
    submsg->flags[7] = submsg->endiannessFlag;

    // HB7: the id octet is the struct's submessageId (not forced to HEARTBEAT).
    // HB8: the intended 4 + 28 octets, no throw (the reference appended the
    // body to a 4-octet buffer and always threw).
    return assembleSubmessage(msg, submsg->submessageId, submsg->flags, &body);
}

// HB9: returns true with the full message (the reference always returned
// false). HB11: 20 + 4 + 28 = 52 octets.
bool CDRMessageCreator::createMessageHeartbeat(CDRMessage_t* msg,
                                               const std::array<std::uint8_t, 12>& guidprefix,
                                               SubmsgHeartbeat_t* submsg) {
    CDRMessage_t sub;
    if (!createSubmessageHeartbeat(&sub, submsg)) return false;
    return assembleMessage(msg, guidprefix, &sub);
}

}  // namespace rtps
}  // namespace moonds

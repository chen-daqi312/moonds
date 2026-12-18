// moonds — GAP submessage encoder (DDSI-RTPS 2.x, 9.4.5.5).
// Each statement of the GapSubmessageEncoder theory (GP1..GP12) is marked
// where it is implemented.
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* submsg) {
    // GP1 / GP2: BIGEND body when the incoming flags[0] is set, LITTLEEND otherwise.
    const Endianness_t endian = submsg->flags[0] ? BIGEND : LITTLEEND;

    // GP11: the body lives on the stack; nothing is leaked.
    CDRMessage_t body;
    body.msg_endian = endian;
    try {
        initCDRMsg(&body, RTPSMESSAGE_MAX_SIZE);
        // GP3: readerId, writerId, gapStart, gapList in that order.
        addEntityId(&body, &submsg->readerId);
        addEntityId(&body, &submsg->writerId);
        addSequenceNumber(&body, &submsg->gapStart);
        // GP5: only the gap list's 64-bit base is written, never its bitmap.
        addSequenceNumberSet(&body, &submsg->gapList);
        // GP4: 4 + 4 + 8 + 8 = 24 octets.
    } catch (const CDRMessageError&) {
        return false;
    }

    // GP6: flags octet 0x80 E. GP7: flags[0] (and [1..6]) cleared after the call.
    submsg->flags = SubmessageFlags{};
    submsg->flags[7] = submsg->endiannessFlag;

    // GP8: the id octet is the struct's submessageId (not forced to GAP).
    // GP9: the intended 4 + 24 octets, no throw (the reference appended the
    // body to a 4-octet buffer and always threw).
    return assembleSubmessage(msg, submsg->submessageId, submsg->flags, &body);
}

// GP10: returns true with the full message (the reference always returned
// false). GP12: 20 + 4 + 24 = 48 octets.
bool CDRMessageCreator::createMessageGap(CDRMessage_t* msg,
                                         const std::array<std::uint8_t, 12>& guidprefix,
                                         SubmsgGap_t* submsg) {
    CDRMessage_t sub;
    if (!createSubmessageGap(&sub, submsg)) return false;
    return assembleMessage(msg, guidprefix, &sub);
}

}  // namespace rtps
}  // namespace moonds

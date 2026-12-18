// moonds — ACKNACK submessage encoder (DDSI-RTPS 2.x, 9.4.5.1).
// Each statement of the AckNackSubmessageEncoder theory (AN1..AN12) is marked
// where it is implemented.
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

// AN1/AN2: BIGEND body when the incoming flags[0] is set, LITTLEEND otherwise.
// AN3: body is readerId, writerId, readerSNState (base only), count in that order.
// AN4: 4 + 4 + 8 + 4 = 20 octets.
// AN5: only the set's 64-bit base is written; the bitmap never reaches the wire.
// AN6: flags octet 0x80 E + 0x40 F.
// AN7: flags[0] (and [1..5]) cleared after the call.
// AN8: the id octet is the struct's submessageId (not forced to ACKNACK).
// AN9: the body lives in a RTPSMESSAGE_MAX_SIZE buffer; assembleSubmessage
//      joins it with a fresh header; no throw, true is returned.
// AN11: the body lives on the stack; nothing is leaked.
bool CDRMessageCreator::createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* submsg) {
    // AN1/AN2: endianness from the incoming flags[0].
    const Endianness_t endian = submsg->flags[0] ? BIGEND : LITTLEEND;

    // AN11: body lives on the stack.
    CDRMessage_t body;
    body.msg_endian = endian;
    try {
        // AN9: body buffer admits RTPSMESSAGE_MAX_SIZE octets.
        initCDRMsg(&body, RTPSMESSAGE_MAX_SIZE);

        // AN3: readerId, writerId, readerSNState (base only), count.
        addEntityId(&body, &submsg->readerId);
        addEntityId(&body, &submsg->writerId);
        // AN5: only the 64-bit base is written; bitmap is not serialized.
        addSequenceNumberSet(&body, &submsg->readerSNState);
        addLong(&body, submsg->count);
        // AN4: 4 + 4 + 8 + 4 = 20 octets.
    } catch (const CDRMessageError&) {
        return false;
    }

    // AN6: flags octet 0x80 E + 0x40 F.
    // AN7: flags[0..5] cleared after the call; flags[6] = F, flags[7] = E.
    submsg->flags = SubmessageFlags{};
    submsg->flags[6] = submsg->finalFlag;
    submsg->flags[7] = submsg->endiannessFlag;

    // AN8: id octet is the struct's submessageId.
    // AN9: assembleSubmessage joins the 4-octet header with the body in one
    //      buffer; no throw, the intended 24-octet submessage is produced.
    return assembleSubmessage(msg, submsg->submessageId, submsg->flags, &body);
}

// AN10: when the submessage is built without error, createMessageAcknack
//       assembles the 20-octet RTPS header followed by the submessage and
//       returns true.  AN12: the intended wire message is 20+4+20 = 44 octets.
bool CDRMessageCreator::createMessageAcknack(CDRMessage_t* msg,
                                             const std::array<std::uint8_t, 12>& guidprefix,
                                             SubmsgAcknack_t* submsg) {
    CDRMessage_t sub;
    if (!createSubmessageAcknack(&sub, submsg)) return false;
    return assembleMessage(msg, guidprefix, &sub);
}

} // namespace rtps
} // namespace moonds


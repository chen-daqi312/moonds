// moonds — ACKNACK submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// AckNackSubmessageSerialization).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* SubM) {
    // The body's byte order is read from the header's flag 0 before the flags are updated:
    // set → BIGEND, clear → LITTLEEND. endiannessFlag does not affect this call's body.
    CDRMessage_t body;
    body.msg_endian = SubM->SubmessageHeader.flags[0] ? BIGEND : LITTLEEND;

    // readerId, writerId, readerSNState (SequenceNumberSet), count (CDR long):
    // 24 bytes plus 4 per bitmap word.
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);
    addSequenceNumberSet(&body, &SubM->readerSNState);
    addLong(&body, SubM->count);

    // The caller's record is updated in place: flag 0 = endiannessFlag, flag 1 = finalFlag,
    // flags 2..7 cleared; the submessage kind is not touched.
    SubM->SubmessageHeader.flags[0] = SubM->endiannessFlag;
    SubM->SubmessageHeader.flags[1] = SubM->finalFlag;
    for (int i = 2; i < 8; ++i) SubM->SubmessageHeader.flags[i] = false;

    // Header (new flags, body w_pos as length), then the body appended.
    SubM->SubmessageHeader.submessageLength = static_cast<uint16_t>(body.w_pos);
    createSubmessageHeader(msg, &SubM->SubmessageHeader, static_cast<uint16_t>(body.w_pos));
    appendMsg(msg, &body);
    return true;
}

bool CDRMessageCreator::createMessageAcknack(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgAcknack_t* SubM) {
    // A default RTPS header gets the first 12 octets of the given prefix and is written first.
    Header_t h;
    h.guidPrefix = guidprefix;
    createHeader(msg, &h);
    // The ACKNACK submessage is built in a fresh buffer and appended after the header.
    CDRMessage_t submsg;
    createSubmessageAcknack(&submsg, SubM);
    appendMsg(msg, &submsg);
    return true;
}

}  // namespace rtps
}  // namespace moonds

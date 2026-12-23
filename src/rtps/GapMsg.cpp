// moonds — GAP submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// GapSubmessageSerialization).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* SubM) {
    // The body's byte order is read from the current header flag 0, before the flags are
    // updated: set → BIGEND, clear → LITTLEEND. endiannessFlag does not affect this call's body.
    CDRMessage_t body;
    body.msg_endian = SubM->SubmessageHeader.flags[0] ? BIGEND : LITTLEEND;

    // readerId (4), writerId (4), gapStart (8) at offset 8, gapList (SequenceNumberSet) from
    // offset 16: 28 bytes plus 4 per bitmap word.
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);
    addSequenceNumber(&body, &SubM->gapStart);
    addSequenceNumberSet(&body, &SubM->gapList);

    // The record is updated in place: flag 0 = endiannessFlag, flags 1..7 cleared;
    // the submessage kind is untouched.
    SubM->SubmessageHeader.flags[0] = SubM->endiannessFlag;
    for (int i = 1; i < 8; ++i) SubM->SubmessageHeader.flags[i] = false;

    // The submessage header (new flags, body w_pos as length), then the body appended.
    SubM->SubmessageHeader.submessageLength = static_cast<uint16_t>(body.w_pos);
    createSubmessageHeader(msg, &SubM->SubmessageHeader, static_cast<uint16_t>(body.w_pos));
    appendMsg(msg, &body);
    return true;
}

bool CDRMessageCreator::createMessageGap(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgGap_t* SubM) {
    // A default RTPS header gets the 12 octets of the given prefix and is written first.
    Header_t h;
    h.guidPrefix = guidprefix;
    createHeader(msg, &h);
    // The GAP submessage is built in a fresh buffer and appended after the header.
    CDRMessage_t submsg;
    createSubmessageGap(&submsg, SubM);
    appendMsg(msg, &submsg);
    return true;
}

}  // namespace rtps
}  // namespace moonds

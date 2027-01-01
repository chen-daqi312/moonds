// moonds — GAP submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// GapSubmessage).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

void CDRMessageCreator::gapFlagStep(SubmsgGap_t* SubM, Endianness_t* tmpEndian) {
    if (SubM->endiannessFlag) { SubM->SubmessageHeader.flags[0] = true; *tmpEndian = BIGEND; }
    else *tmpEndian = LITTLEEND;
}

// Sentences 1-2: the body is readerId (4) ++ writerId (4) ++ gapStart (8) ++ gapList (8-octet base,
// then the bitmap tail) = 24 + tail octets, written into a fresh BIGEND buffer before the flags are
// examined, so its octets do not depend on endiannessFlag. There is no count field.
bool CDRMessageCreator::serializeGapBody(CDRMessage_t* body, const SubmsgGap_t* SubM) {
    body->msg_endian = BIGEND;
    return addEntityId(body, &SubM->readerId) && addEntityId(body, &SubM->writerId) &&
           addSequenceNumber(body, &SubM->gapStart) && addSequenceNumberSet(body, &SubM->gapList);
}
// Sentence 3: flags reset to 0 (the caller's previous flags are ignored), then 8 passes OR-ing BIT(0)
// when endiannessFlag; Gap has no other flag, so the flags are 0 or 1 and 8 passes equal one.
// Sentence 4: endiannessFlag declares BIGEND, otherwise LITTLEEND (the receiver reads bit 0 = 1 as
// little-endian).
Endianness_t CDRMessageCreator::computeGapFlags(SubmsgGap_t* SubM) {
    for (bool& f : SubM->SubmessageHeader.flags) f = false;
    Endianness_t declared = BIGEND;
    for (int pass = 0; pass < 8; ++pass) gapFlagStep(SubM, &declared);
    return declared;
}
bool CDRMessageCreator::createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* SubM) {
    CDRMessage_t body;
    serializeGapBody(&body, SubM);                      // sentences 1-2
    body.msg_endian = computeGapFlags(SubM);            // sentences 3-4 (declared after the body)
    SubmessageHeader_t& sh = SubM->SubmessageHeader;

    // Submessage header: the id as the caller gave it (not forced to GAP), the computed flags, the
    // body length in the output's byte order; then the body. The output length is set to its
    // position.
    sh.submessageLength = body.w_pos;
    createSubmessageHeader(msg, &sh, body.w_pos);
    appendMsg(msg, &body);
    msg->length = msg->w_pos;
    return true;  // no step reports failure: the result is always true
}

bool CDRMessageCreator::createMessageGap(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgGap_t* SubM) {
    // A default RTPS header (protocol version, vendor unknown) with the 12-octet GUID prefix.
    Header_t h;
    h.guidPrefix = guidprefix;
    CDRMessage_t header;  // the header gets its own 20-octet buffer
    createHeader(&header, &h);
    appendMsg(msg, &header);
    // The GAP submessage is built in a fresh big-endian temporary and appended.
    CDRMessage_t submsg;
    submsg.msg_endian = BIGEND;
    createSubmessageGap(&submsg, SubM);
    appendMsg(msg, &submsg);
    // The length is set to the position.
    msg->length = msg->w_pos;
    return true;
}

}  // namespace rtps
}  // namespace moonds

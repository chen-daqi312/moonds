// moonds — GAP submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// GapSubmessage).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

void CDRMessageCreator::gapFlagStep(SubmsgGap_t* SubM, Endianness_t* tmpEndian) {
    if (SubM->endiannessFlag) { SubM->SubmessageHeader.flags[0] = true; *tmpEndian = BIGEND; }
    else *tmpEndian = LITTLEEND;
}

bool CDRMessageCreator::createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* SubM) {
    // The body goes into a fresh temporary, in its initial byte order, before any flag is looked
    // at: readerId (4), writerId (4), gapStart (8), gapList (base 8, numBits 4, 4 per bitmap
    // word). There is no count field; the flag never changes these bytes.
    CDRMessage_t body;
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);
    addSequenceNumber(&body, &SubM->gapStart);
    addSequenceNumberSet(&body, &SubM->gapList);

    // Flags octet reset to 0, then the 8-pass loop: bit 0 / BIGEND when endiannessFlag (LITTLEEND
    // otherwise). One pass equals eight. Computed in the caller's header, so stored back there.
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    for (bool& f : sh.flags) f = false;
    for (int i = 7; i >= 0; --i) gapFlagStep(SubM, &body.msg_endian);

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

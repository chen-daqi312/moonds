// moonds — ACKNACK submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// AckNackSubmessage).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

void CDRMessageCreator::acknackFlagStep(SubmsgAcknack_t* SubM, Endianness_t* tmpEndian) {
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    if (SubM->endiannessFlag) { sh.flags[0] = true; *tmpEndian = BIGEND; }
    else *tmpEndian = LITTLEEND;
    if (SubM->finalFlag) sh.flags[1] = true;
}

bool CDRMessageCreator::createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* SubM) {
    // The body goes into a fresh temporary, in its initial byte order, before any flag is looked
    // at: readerId (4), writerId (4), readerSNState (base 8, numBits 4, 4 per bitmap word),
    // count (4). Neither the flags nor the previous flags octet change these bytes.
    CDRMessage_t body;
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);
    addSequenceNumberSet(&body, &SubM->readerSNState);
    addLong(&body, SubM->count);

    // Flags octet reset to 0, then the 8-pass loop: bit 0 / BIGEND when endiannessFlag (LITTLEEND
    // otherwise), bit 1 when finalFlag. One pass equals eight. The flags are computed in the
    // caller's own header, so they are stored back there.
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    for (bool& f : sh.flags) f = false;
    for (int i = 7; i >= 0; --i) acknackFlagStep(SubM, &body.msg_endian);

    // Submessage header: the id as the caller gave it (not forced to ACKNACK), the computed flags,
    // the body length in the output's byte order; then the body. The output length is set to its
    // position.
    sh.submessageLength = body.w_pos;
    createSubmessageHeader(msg, &sh, body.w_pos);
    appendMsg(msg, &body);
    msg->length = msg->w_pos;
    return true;  // no step reports failure: the result is always true
}

bool CDRMessageCreator::createMessageAcknack(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgAcknack_t* SubM) {
    // A default RTPS header (protocol version, vendor unknown) with the 12-octet GUID prefix.
    Header_t h;
    h.guidPrefix = guidprefix;
    CDRMessage_t header;  // the header gets its own 20-octet buffer
    createHeader(&header, &h);
    appendMsg(msg, &header);
    // The ACKNACK submessage is built in a fresh big-endian temporary and appended.
    CDRMessage_t submsg;
    submsg.msg_endian = BIGEND;
    createSubmessageAcknack(&submsg, SubM);
    appendMsg(msg, &submsg);
    // The length is set to the position.
    msg->length = msg->w_pos;
    return true;
}

}  // namespace rtps
}  // namespace moonds

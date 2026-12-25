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

// Sentences 1-2: the body is readerId (4) ++ writerId (4) ++ readerSNState (8-octet base, then the
// bitmap tail) ++ count (int32, 4) = 20 + tail octets, written into a fresh BIGEND buffer before the
// flags are examined, so its octets do not depend on endiannessFlag.
bool CDRMessageCreator::serializeAcknackBody(CDRMessage_t* body, const SubmsgAcknack_t* SubM) {
    body->msg_endian = BIGEND;
    return addEntityId(body, &SubM->readerId) && addEntityId(body, &SubM->writerId) &&
           addSequenceNumberSet(body, &SubM->readerSNState) && addLong(body, SubM->count);
}

// Sentence 3: flags reset to 0 (the caller's previous flags are ignored), then 8 passes OR-ing BIT(0)
// when endiannessFlag and BIT(1) when finalFlag; 8 passes equal one, no other bit is set.
// Sentence 4: endiannessFlag declares BIGEND, otherwise LITTLEEND (the receiver reads bit 0 = 1 as
// little-endian: the opposite mapping).
Endianness_t CDRMessageCreator::computeAcknackFlags(SubmsgAcknack_t* SubM) {
    for (bool& f : SubM->SubmessageHeader.flags) f = false;
    Endianness_t declared = BIGEND;
    for (int pass = 0; pass < 8; ++pass) acknackFlagStep(SubM, &declared);
    return declared;
}

bool CDRMessageCreator::createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* SubM) {
    CDRMessage_t body;
    serializeAcknackBody(&body, SubM);                // sentences 1-2
    body.msg_endian = computeAcknackFlags(SubM);      // sentences 3-4 (declared after the body)

    // Sentence 5: the header is the caller's submessageId (not overwritten), the flags and the body
    // length (16 bits). Sentence 6: a 4-octet output (createSubmessageHeader's size) refuses the body,
    // leaving only the header; sentence 7: with room for everything, header ++ body.
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    sh.submessageLength = body.w_pos;
    createSubmessageHeader(msg, &sh, body.w_pos);
    appendMsg(msg, &body);
    msg->length = msg->w_pos;
    return true;  // no step reports failure: the result is always true
}

bool CDRMessageCreator::createMessageAcknack(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgAcknack_t* SubM) {
    // Sentence 6: a 20-octet output (createHeader's size) keeps only the RTPS header; sentence 7:
    // with room for everything the message is header ++ submessage header ++ body, 44 + tail octets.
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

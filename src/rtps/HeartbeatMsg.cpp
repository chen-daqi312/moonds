// moonds — HEARTBEAT submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// HeartbeatSubmessageSerialization).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

void CDRMessageCreator::heartbeatFlagStep(SubmsgHeartbeat_t* SubM, Endianness_t* tmpEndian) {
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    if (SubM->endiannessFlag) { sh.flags[0] = true; *tmpEndian = BIGEND; }
    else *tmpEndian = LITTLEEND;
    if (SubM->finalFlag) sh.flags[1] = true;
    if (SubM->livelinessFlag) sh.flags[2] = true;
}

// Sentences 1-2: the body is readerId (4) ++ writerId (4) ++ firstSN (8) ++ lastSN (8) ++ count
// (int32, 4) = always 28 octets, written into a fresh BIGEND buffer before the flags are examined,
// so its octets do not depend on endiannessFlag.
bool CDRMessageCreator::serializeHeartbeatBody(CDRMessage_t* body, const SubmsgHeartbeat_t* SubM) {
    body->msg_endian = BIGEND;
    return addEntityId(body, &SubM->readerId) && addEntityId(body, &SubM->writerId) &&
           addSequenceNumber(body, &SubM->firstSN) && addSequenceNumber(body, &SubM->lastSN) &&
           addLong(body, SubM->count);
}

// Sentence 3: flags reset to 0 (previous flags ignored), then 8 passes OR-ing BIT(0) when
// endiannessFlag, BIT(1) when finalFlag, BIT(2) when livelinessFlag; 8 passes equal one, no bit above 2.
// Sentence 4: endiannessFlag declares BIGEND, otherwise LITTLEEND (the receiver reads bit 0 = 1 as
// little-endian).
Endianness_t CDRMessageCreator::computeHeartbeatFlags(SubmsgHeartbeat_t* SubM) {
    for (bool& f : SubM->SubmessageHeader.flags) f = false;
    Endianness_t declared = BIGEND;
    for (int pass = 0; pass < 8; ++pass) heartbeatFlagStep(SubM, &declared);
    return declared;
}

bool CDRMessageCreator::createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* SubM) {
    CDRMessage_t body;
    serializeHeartbeatBody(&body, SubM);                // sentences 1-2
    body.msg_endian = computeHeartbeatFlags(SubM);      // sentences 3-4 (declared after the body)

    // Sentence 5: the header is the caller's submessageId, the flags and the body length 28.
    // Sentence 6: a 4-octet output refuses the body (bare header); sentence 7: room for all → header ++ body.
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    sh.submessageLength = body.w_pos;
    createSubmessageHeader(msg, &sh, body.w_pos);
    appendMsg(msg, &body);
    msg->length = msg->w_pos;
    return true;  // the reference's catch(int) path is unreachable
}

bool CDRMessageCreator::createMessageHeartbeat(CDRMessage_t* msg, const GuidPrefix_t& guidprefix,
                                               SubmsgHeartbeat_t* SubM) {
    // Sentence 6: a 20-octet output keeps only the RTPS header; sentence 7: with a capacity of at
    // least 52 the message is header ++ submessage header ++ body, exactly 52 octets.
    // A default RTPS header with the 12-octet GUID prefix is written first.
    Header_t h;
    h.guidPrefix = guidprefix;
    CDRMessage_t header;  // the header gets its own 20-octet buffer
    createHeader(&header, &h);
    appendMsg(msg, &header);
    // The HEARTBEAT submessage is built in a fresh buffer and appended after the header.
    CDRMessage_t submsg;
    submsg.msg_endian = BIGEND;  // a fresh big-endian temporary
    createSubmessageHeartbeat(&submsg, SubM);
    appendMsg(msg, &submsg);
    // The length is set to the position.
    msg->length = msg->w_pos;
    return true;
}

}  // namespace rtps
}  // namespace moonds

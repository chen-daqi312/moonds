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

bool CDRMessageCreator::createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* SubM) {
    // The body goes into a fresh temporary, in its initial byte order, before any flag is looked
    // at: readerId (4), writerId (4), firstSN (8), lastSN (8), count (4) = 28 octets.
    CDRMessage_t body;
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);
    addSequenceNumber(&body, &SubM->firstSN);
    addSequenceNumber(&body, &SubM->lastSN);
    addLong(&body, SubM->count);

    // Flags octet reset to 0, then the 8-pass loop: bit 0 / BIGEND when endiannessFlag (LITTLEEND
    // otherwise), bit 1 when finalFlag, bit 2 when livelinessFlag. One pass equals eight.
    SubmessageHeader_t& sh = SubM->SubmessageHeader;
    for (bool& f : sh.flags) f = false;
    for (int i = 7; i >= 0; --i) heartbeatFlagStep(SubM, &body.msg_endian);

    // Submessage header: the id as the caller gave it, the computed flags, the body length in the
    // output's byte order; then the body. The output length is set to its position.
    sh.submessageLength = body.w_pos;
    createSubmessageHeader(msg, &sh, body.w_pos);
    appendMsg(msg, &body);
    msg->length = msg->w_pos;
    return true;  // the reference's catch(int) path is unreachable
}

bool CDRMessageCreator::createMessageHeartbeat(CDRMessage_t* msg, const GuidPrefix_t& guidprefix,
                                               SubmsgHeartbeat_t* SubM) {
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

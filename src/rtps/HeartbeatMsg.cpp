// moonds — HEARTBEAT submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// HeartbeatSubmessageSerialization).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* SubM) {
    // The body's byte order comes from the CURRENT header flag 0 (set → BIGEND, clear → LITTLEEND);
    // it is read before the flags are updated, so endiannessFlag does not affect this call.
    CDRMessage_t body;
    body.msg_endian = SubM->SubmessageHeader.flags[0] ? BIGEND : LITTLEEND;

    // readerId (0), writerId (4), firstSN (8), lastSN (16), count as CDR long (24): 28 bytes.
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);
    addSequenceNumber(&body, &SubM->firstSN);
    addSequenceNumber(&body, &SubM->lastSN);
    addLong(&body, SubM->count);

    // The body is exactly RTPSMESSAGE_HEARTBEAT_BODY_SIZE (28) octets.
    if (body.w_pos != RTPSMESSAGE_HEARTBEAT_BODY_SIZE) return false;

    // Record updated in place: flags 0,1,2 = endiannessFlag, finalFlag, livelinessFlag; 3..7 cleared;
    // the submessage kind is untouched.
    SubM->SubmessageHeader.flags[0] = SubM->endiannessFlag;
    SubM->SubmessageHeader.flags[1] = SubM->finalFlag;
    SubM->SubmessageHeader.flags[2] = SubM->livelinessFlag;
    for (int i = 3; i < 8; ++i) SubM->SubmessageHeader.flags[i] = false;

    // Submessage header (new flags, body w_pos as length), then the body appended.
    SubM->SubmessageHeader.submessageLength = static_cast<uint16_t>(body.w_pos);
    createSubmessageHeader(msg, &SubM->SubmessageHeader, static_cast<uint16_t>(body.w_pos));
    appendMsg(msg, &body);
    return true;
}

bool CDRMessageCreator::createMessageHeartbeat(CDRMessage_t* msg, const GuidPrefix_t& guidprefix,
                                               SubmsgHeartbeat_t* SubM) {
    // A default RTPS header with the 12-octet GUID prefix is written first.
    Header_t h;
    h.guidPrefix = guidprefix;
    createHeader(msg, &h);
    // The HEARTBEAT submessage is built in a fresh buffer and appended after the header.
    CDRMessage_t submsg;
    createSubmessageHeartbeat(&submsg, SubM);
    appendMsg(msg, &submsg);
    return true;
}

}  // namespace rtps
}  // namespace moonds

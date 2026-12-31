// moonds — DATA submessage and message (clean-room; behaviour from .einsteinOS/theory.md,
// DataSubmessageSerialization).
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageData(CDRMessage_t* msg, SubmsgData_t* SubM) {
    const bool* flags = SubM->SubmessageHeader.flags;

    // A fresh, empty buffer holds the body; its byte order comes from header flag 0
    // (set → BIGEND, clear → LITTLEEND). The bool fields of the record are not consulted.
    CDRMessage_t body;
    body.msg_endian = flags[0] ? BIGEND : LITTLEEND;

    // Extra flags (a zero ushort), octetsToInlineQos, readerId, writerId: 12 bytes.
    // writerSN is not written by this version.
    addUshort(&body, 0);
    addUshort(&body, RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG);
    addEntityId(&body, &SubM->readerId);
    addEntityId(&body, &SubM->writerId);

    // Flag 1 (InlineQoS): every parameter in order, closed by PID_SENTINEL and a zero ushort.
    if (flags[1]) {
        for (const Parameter_t& p : SubM->inlineQos) addParameter(&body, &p);
        addUshort(&body, PID_SENTINEL);
        addUshort(&body, 0);
    }

    // Flag 2 (Data) or flag 3 (Key): the payload, as is in DEFAULT_ENDIAN, reversed otherwise.
    if (flags[2] || flags[3]) {
        const uint32_t n = static_cast<uint32_t>(SubM->serializedPayload.size());
        if (body.msg_endian == DEFAULT_ENDIAN) addData(&body, SubM->serializedPayload.data(), n);
        else addDataReversed(&body, SubM->serializedPayload.data(), n);
    }

    // The submessage header with the body's w_pos as length, then the body appended.
    // The DATA flag octet carries E, Q, D, K in bits 0..3 only; bits 4..7 are cleared on the wire.
    SubmessageHeader_t sh = SubM->SubmessageHeader;
    const octet fo = dataFlagsOctet(flags[0], flags[1], flags[2], flags[3]);
    for (int i = 0; i < 8; ++i) sh.flags[i] = ((fo >> i) & 1) != 0;
    createSubmessageHeader(msg, &sh, static_cast<uint16_t>(body.w_pos));
    appendMsg(msg, &body);
    return true;
}

bool CDRMessageCreator::createMessageData(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgData_t* SubM) {
    // A default RTPS header gets the given GUID prefix; it is built in its own buffer and
    // appended first.
    Header_t h;
    h.guidPrefix = guidprefix;
    CDRMessage_t header;
    createHeader(&header, &h);
    appendMsg(msg, &header);
    // The DATA submessage is built in a fresh buffer and appended after the header.
    CDRMessage_t submsg;
    createSubmessageData(&submsg, SubM);
    appendMsg(msg, &submsg);
    return true;
}

}  // namespace rtps
}  // namespace moonds

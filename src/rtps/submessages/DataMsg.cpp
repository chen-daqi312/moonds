// moonds — DATA submessage encoder (DDSI-RTPS 2.x, 9.4.5.3).
// Each statement of the DataSubmessageEncoder theory (DT1..DT15) is marked
// where it is implemented.
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

bool CDRMessageCreator::createSubmessageData(CDRMessage_t* msg, SubmsgData_t* submsg) {
    // DT1: the body endianness comes from the incoming flags[0].
    const Endianness_t endian = submsg->flags[0] ? BIGEND : LITTLEEND;

    // DT6: the QoS / payload gates read the caller's flags[1..3], not
    // inlineQosFlag, dataFlag or keyFlag; they are sampled before DT8 clears them.
    const bool withQos = submsg->flags[1];
    const bool withPayload = submsg->flags[2] || submsg->flags[3];

    // DT14: the body lives on the stack, so nothing is leaked (the reference
    // allocated it with new and never deleted it).
    CDRMessage_t body;
    body.msg_endian = endian;
    try {
        // DT11: the body buffer admits RTPSMESSAGE_MAX_SIZE octets; a longer
        // body throws inside and the function returns false.
        initCDRMsg(&body, RTPSMESSAGE_MAX_SIZE);

        // DT2: extraFlags 0, octetsToInlineQos, readerId, writerId, writerSN.
        addUshort(&body, 0);
        addUshort(&body, RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG);
        addEntityId(&body, &submsg->readerId);
        addEntityId(&body, &submsg->writerId);
        addSequenceNumber(&body, &submsg->writerSN);

        // DT3: each parameter takes 4 + length octets; PID_SENTINEL, length 0 ends the list.
        if (withQos) {
            for (const Parameter_t& p : submsg->inlineQos) addParameter(&body, &p);
            addUshort(&body, PID_SENTINEL);
            addUshort(&body, 0);
        }

        // DT4: the payload is copied as is in a DEFAULT_ENDIAN message and
        // reversed as a whole otherwise.
        if (withPayload) {
            const auto n = static_cast<std::uint32_t>(submsg->serializedPayload.size());
            if (endian == DEFAULT_ENDIAN) addData(&body, submsg->serializedPayload.data(), n);
            else addDataReversed(&body, submsg->serializedPayload.data(), n);
        }
        // DT5: body.w_pos is now 20 + (QoS block if flags[1]) + (payload if flags[2] || flags[3]).
    } catch (const CDRMessageError&) {
        return false;  // DT11
    }

    // DT7: flags octet 0x80 E + 0x40 Q + 0x20 D + 0x10 K.
    // DT8: flags[0..3] are cleared after the call.
    submsg->flags = SubmessageFlags{};
    submsg->flags[4] = submsg->keyFlag;
    submsg->flags[5] = submsg->dataFlag;
    submsg->flags[6] = submsg->inlineQosFlag;
    submsg->flags[7] = submsg->endiannessFlag;

    // DT9: the id octet is the struct's submessageId (not forced to DATA).
    // DT10: a body that fits yields the intended 4 + body octets (the
    // reference appended it to a 4-octet buffer and threw).
    return assembleSubmessage(msg, submsg->submessageId, submsg->flags, &body);
}

// DT12: when the body fits, the message is built and true is returned (the
// reference returned false). DT13: when the body is too long, false is
// returned and no header-only message is reported as success.
// DT15: the message is 20 + 4 + body octets.
bool CDRMessageCreator::createMessageData(CDRMessage_t* msg,
                                          const std::array<std::uint8_t, 12>& guidprefix,
                                          SubmsgData_t* submsg) {
    CDRMessage_t sub;
    if (!createSubmessageData(&sub, submsg)) return false;
    return assembleMessage(msg, guidprefix, &sub);
}

}  // namespace rtps
}  // namespace moonds

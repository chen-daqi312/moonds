// moonds — CDR message buffer and RTPS message creator.
#include "moonds/rtps/CDRMessageCreator.hpp"

#include <algorithm>
#include <cstring>

namespace moonds {
namespace rtps {

#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
const Endianness_t DEFAULT_ENDIAN = BIGEND;
#else
const Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#endif

std::uint8_t flagsOctet(const SubmessageFlags& flags) {
    std::uint8_t octet = 0;
    for (std::size_t i = 0; i < flags.size(); ++i) {
        if (flags[i]) octet = static_cast<std::uint8_t>(octet | (1u << i));
    }
    return octet;
}

CDRMessageCreator::CDRMessageCreator() {
}

CDRMessageCreator::~CDRMessageCreator() {
}

// Empties the message and admits exactly `size` octets; msg_endian is kept.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg, std::uint32_t size) {
    msg->buffer.assign(size, 0);
    msg->buffer.shrink_to_fit();
    msg->w_pos = 0;
    msg->max_size = size;
    return true;
}

// Appends `length` octets when w_pos + length <= max_size, else throws 101.
bool CDRMessageCreator::addData(CDRMessage_t* msg, const std::uint8_t* data, std::uint32_t length) {
    const std::uint64_t end = static_cast<std::uint64_t>(msg->w_pos) + length;
    if (end > msg->max_size) throw CDRMessageError(ERR_CDRMESSAGE_BUFFER_FULL);
    if (msg->buffer.size() < end) msg->buffer.resize(msg->max_size, 0);
    if (length > 0) std::memcpy(msg->buffer.data() + msg->w_pos, data, length);
    msg->w_pos = static_cast<std::uint32_t>(end);
    return true;
}

// Same bound as addData; the octets are written in reverse order.
bool CDRMessageCreator::addDataReversed(CDRMessage_t* msg, const std::uint8_t* data,
                                        std::uint32_t length) {
    std::vector<std::uint8_t> reversed(data, data + length);
    std::reverse(reversed.begin(), reversed.end());
    return addData(msg, reversed.data(), length);
}

// The second message's written octets go after the first's.
bool CDRMessageCreator::appendMsg(CDRMessage_t* first, const CDRMessage_t* second) {
    return addData(first, second->buffer.data(), second->w_pos);
}

// Host octet order when msg_endian == DEFAULT_ENDIAN, reversed otherwise.
bool CDRMessageCreator::addNative(CDRMessage_t* msg, const void* value, std::uint32_t length) {
    const auto* bytes = static_cast<const std::uint8_t*>(value);
    if (msg->msg_endian == DEFAULT_ENDIAN) return addData(msg, bytes, length);
    return addDataReversed(msg, bytes, length);
}

bool CDRMessageCreator::addOctet(CDRMessage_t* msg, std::uint8_t octet) {
    return addData(msg, &octet, 1);
}

bool CDRMessageCreator::addUshort(CDRMessage_t* msg, std::uint16_t value) {
    return addNative(msg, &value, sizeof value);
}

bool CDRMessageCreator::addLong(CDRMessage_t* msg, std::int32_t value) {
    return addNative(msg, &value, sizeof value);
}

bool CDRMessageCreator::addULong(CDRMessage_t* msg, std::uint32_t value) {
    return addNative(msg, &value, sizeof value);
}

bool CDRMessageCreator::addLongLong(CDRMessage_t* msg, std::int64_t value) {
    return addNative(msg, &value, sizeof value);
}

// key0,key1,key2,kind for BIGEND; kind,key2,key1,key0 otherwise.
bool CDRMessageCreator::addEntityId(CDRMessage_t* msg, const EntityId_t* id) {
    std::uint8_t octets[4];
    if (msg->msg_endian == BIGEND) {
        octets[0] = id->entityKey[0];
        octets[1] = id->entityKey[1];
        octets[2] = id->entityKey[2];
        octets[3] = id->entityKind;
    } else {
        octets[0] = id->entityKind;
        octets[1] = id->entityKey[2];
        octets[2] = id->entityKey[1];
        octets[3] = id->entityKey[0];
    }
    return addData(msg, octets, 4);
}

// id, length, then the value; the value is reversed as a whole in a
// message whose endianness is not DEFAULT_ENDIAN.
bool CDRMessageCreator::addParameter(CDRMessage_t* msg, const Parameter_t* param) {
    const auto length = static_cast<std::uint32_t>(param->value.size());
    addUshort(msg, param->parameterId);
    addUshort(msg, static_cast<std::uint16_t>(length));
    if (msg->msg_endian == DEFAULT_ENDIAN) return addData(msg, param->value.data(), length);
    return addDataReversed(msg, param->value.data(), length);
}

// high as a long, then low as an unsigned long.
bool CDRMessageCreator::addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn) {
    addLong(msg, sn->high);
    return addULong(msg, sn->low);
}

// Only base.to64long() is written; the bitmap is not serialized.
bool CDRMessageCreator::addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns) {
    return addLongLong(msg, sns->base.to64long());
}

// 'R','T','P','S', version, vendor id, 12-octet GUID prefix: fills a
// 20-octet buffer exactly.
bool CDRMessageCreator::createHeader(CDRMessage_t* msg, const Header_t* header) {
    try {
        initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE);
        const std::uint8_t magic[4] = {'R', 'T', 'P', 'S'};
        addData(msg, magic, 4);
        addOctet(msg, header->version.major);
        addOctet(msg, header->version.minor);
        addOctet(msg, header->vendorId[0]);
        addOctet(msg, header->vendorId[1]);
        addData(msg, header->guidPrefix.data(), 12);
    } catch (const CDRMessageError&) {
        return false;
    }
    return true;
}

// Re-initializes to 4 octets: id, flags octet, length (in msg_endian).
bool CDRMessageCreator::createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* header,
                                               std::uint16_t submsgsize) {
    try {
        initCDRMsg(msg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
        addOctet(msg, header->submessageId);
        addOctet(msg, flagsOctet(header->flags));
        addUshort(msg, submsgsize);
    } catch (const CDRMessageError&) {
        return false;
    }
    return true;
}

// ACKNACK: body endianness from the incoming flags[0]; body is readerId,
// writerId, readerSNState (base only), count = 20 octets; header flags are
// 0x80*E + 0x40*F with flags[0] cleared; id octet is submsg->submessageId.
// The header and body are assembled in a buffer large enough for both
// (the reference wrote the header into a 4-octet buffer and then failed to
// append the body; moonds produces the intended 24-octet submessage).
bool CDRMessageCreator::createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* submsg) {
    const Endianness_t endian = submsg->flags[0] ? BIGEND : LITTLEEND;
    try {
        CDRMessage_t body;
        body.msg_endian = endian;
        initCDRMsg(&body, RTPSMESSAGE_MAX_SIZE);
        addEntityId(&body, &submsg->readerId);
        addEntityId(&body, &submsg->writerId);
        addSequenceNumberSet(&body, &submsg->readerSNState);
        addLong(&body, submsg->count);

        submsg->flags = SubmessageFlags{};
        submsg->flags[6] = submsg->finalFlag;
        submsg->flags[7] = submsg->endiannessFlag;

        SubmessageHeader_t sh;
        sh.submessageId = submsg->submessageId;
        sh.flags = submsg->flags;
        CDRMessage_t head;
        head.msg_endian = endian;
        if (!createSubmessageHeader(&head, &sh, static_cast<std::uint16_t>(body.w_pos))) return false;

        msg->msg_endian = endian;
        initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE);
        appendMsg(msg, &head);
        appendMsg(msg, &body);
    } catch (const CDRMessageError&) {
        return false;
    }
    return true;
}

// 20-octet header (version 2.1, vendor id unknown, caller's prefix) followed
// by one ACKNACK submessage: 44 octets.
bool CDRMessageCreator::createMessageAcknack(CDRMessage_t* msg,
                                             const std::array<std::uint8_t, 12>& guidprefix,
                                             SubmsgAcknack_t* submsg) {
    Header_t h;
    h.guidPrefix = guidprefix;
    CDRMessage_t head;
    CDRMessage_t sub;
    if (!createHeader(&head, &h)) return false;
    if (!createSubmessageAcknack(&sub, submsg)) return false;
    try {
        initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE);
        appendMsg(msg, &head);
        appendMsg(msg, &sub);
    } catch (const CDRMessageError&) {
        return false;
    }
    return true;
}

// Submessage = 4-octet header + body, in a buffer sized for both (the
// reference wrote the header into a 4-octet buffer and then threw on the
// body append; moonds produces the intended 4 + body octets). The header's
// length field is written in the body's endianness.
bool CDRMessageCreator::assembleSubmessage(CDRMessage_t* msg, std::uint8_t submessageId,
                                           const SubmessageFlags& flags,
                                           const CDRMessage_t* body) {
    try {
        SubmessageHeader_t sh;
        sh.submessageId = submessageId;
        sh.flags = flags;
        CDRMessage_t head;
        head.msg_endian = body->msg_endian;
        if (!createSubmessageHeader(&head, &sh, static_cast<std::uint16_t>(body->w_pos))) return false;
        msg->msg_endian = body->msg_endian;
        initCDRMsg(msg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE + body->w_pos);
        appendMsg(msg, &head);
        appendMsg(msg, body);
    } catch (const CDRMessageError&) {
        return false;
    }
    return true;
}

// Message = 20-octet header (version 2.1, vendor id unknown, caller's
// prefix) + one submessage, in a buffer sized for both.
bool CDRMessageCreator::assembleMessage(CDRMessage_t* msg,
                                        const std::array<std::uint8_t, 12>& guidprefix,
                                        const CDRMessage_t* submessage) {
    Header_t h;
    h.guidPrefix = guidprefix;
    CDRMessage_t head;
    if (!createHeader(&head, &h)) return false;
    try {
        initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE + submessage->w_pos);
        appendMsg(msg, &head);
        appendMsg(msg, submessage);
    } catch (const CDRMessageError&) {
        return false;
    }
    return true;
}

}  // namespace rtps
}  // namespace moonds

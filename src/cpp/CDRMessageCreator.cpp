#include "moonds/CDRMessageCreator.h"
#include "moonds/rtps_error_codes.h"

#include <cstdlib>
#include <cstring>

namespace moonds {
namespace rtps {

// DEFAULT_ENDIAN is defined in rtps_common.h via preprocessor selection:
// __LITTLE_ENDIAN__ → LITTLEEND, __BIG_ENDIAN__ → BIGEND, else → LITTLEEND.
// On gcc/Linux neither macro is defined, so DEFAULT_ENDIAN = LITTLEEND.

CDRMessageCreator::CDRMessageCreator() {
    // empty body
}

CDRMessageCreator::~CDRMessageCreator() { int _d = 0; (void)_d; }

// initCDRMsg(msg, size): free previous buffer, allocate size bytes, w_pos = 0.
// Does not change msg_endian. Always returns true.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg, uint32_t size) {
    if (msg->buffer) {
        free(msg->buffer);
    }
    msg->buffer = (octet*)malloc(size);
    msg->max_size = size;
    msg->w_pos = 0;
    memset(msg->buffer, 0, size);
    return true;
}

// initCDRMsg(msg): same with RTPSMESSAGE_MAX_SIZE.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg) {
    return initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE);
}

// addData: if w_pos + length > max_size, return false (ERR_CDRMESSAGE_BUFFER_FULL).
// Otherwise memcpy data into buffer at w_pos and advance w_pos by length.
bool CDRMessageCreator::addData(CDRMessage_t* msg, const octet* data, uint32_t length) {
    if (msg->w_pos + length > msg->max_size) {
        return false;
    }
    memcpy(&msg->buffer[msg->w_pos], data, length);
    msg->w_pos += length;
    return true;
}

// addDataReversed: same bound check, writes data[length-1-i] at position w_pos+i.
bool CDRMessageCreator::addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length) {
    if (msg->w_pos + length > msg->max_size) {
        return false;
    }
    for (uint32_t i = 0; i < length; i++) {
        msg->buffer[msg->w_pos + i] = data[length - 1 - i];
    }
    msg->w_pos += length;
    return true;
}

// addOctet: one-byte addData.
bool CDRMessageCreator::addOctet(CDRMessage_t* msg, octet o) {
    return addData(msg, &o, 1);
}

// addUshort: writes host-native order when msg_endian == DEFAULT_ENDIAN,
// otherwise the two bytes swapped (o[1] then o[0] as separate writes).
bool CDRMessageCreator::addUshort(CDRMessage_t* msg, uint16_t us) {
    octet bytes[2];
    memcpy(bytes, &us, 2); // host-native order: lo, hi on little-endian

    if (msg->msg_endian == DEFAULT_ENDIAN) {
        return addData(msg, bytes, 2);
    } else {
        // non-default: write high byte then low byte
        if (!addData(msg, &bytes[1], 1)) return false;
        return addData(msg, &bytes[0], 1);
    }
}

// addEntityId: four addOctet calls.
// Big endian: key0, key1, key2, kind.
// Little endian: kind, key2, key1, key0 (exact reverse).
bool CDRMessageCreator::addEntityId(CDRMessage_t* msg, const EntityId_t* id) {
    if (msg->msg_endian == BIGEND) {
        if (!addOctet(msg, id->value[0])) return false;
        if (!addOctet(msg, id->value[1])) return false;
        if (!addOctet(msg, id->value[2])) return false;
        if (!addOctet(msg, id->value[3])) return false;
    } else {
        if (!addOctet(msg, id->value[3])) return false;
        if (!addOctet(msg, id->value[2])) return false;
        if (!addOctet(msg, id->value[1])) return false;
        if (!addOctet(msg, id->value[0])) return false;
    }
    return true;
}

// addParameter: writes parameterId, length (as ushorts), then length bytes of value.
// In non-DEFAULT_ENDIAN the value bytes are byte-reversed.
bool CDRMessageCreator::addParameter(CDRMessage_t* msg, const Parameter_t* param) {
    if (!addUshort(msg, param->parameterId)) return false;
    if (!addUshort(msg, param->length)) return false;
    if (msg->msg_endian == DEFAULT_ENDIAN) {
        if (!addData(msg, param->value, param->length)) return false;
    } else {
        if (!addDataReversed(msg, param->value, param->length)) return false;
    }
    return true;
}

// appendMsg(first, second): addData(first, second->buffer, second->w_pos).
// Copies exactly the written part of second into first.
bool CDRMessageCreator::appendMsg(CDRMessage_t* first, CDRMessage_t* second) {
    return addData(first, second->buffer, second->w_pos);
}

// createHeader: init msg to RTPSMESSAGE_HEADER_SIZE, then write 20 bytes:
// 'R','T','P','S', version major/minor, vendorId[2], guidPrefix[12].
// Always succeeds (the 20 bytes always fit in a 20-byte buffer).
bool CDRMessageCreator::createHeader(CDRMessage_t* msg, const Header_t* header) {
    initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE);
    bool valid = true;
    valid &= addOctet(msg, 'R');
    valid &= addOctet(msg, 'T');
    valid &= addOctet(msg, 'P');
    valid &= addOctet(msg, 'S');
    valid &= addOctet(msg, header->version.m_major);
    valid &= addOctet(msg, header->version.m_minor);
    valid &= addOctet(msg, header->vendorId.value[0]);
    valid &= addOctet(msg, header->vendorId.value[1]);
    for (int i = 0; i < 12; i++) {
        valid &= addOctet(msg, header->guidPrefix[i]);
    }
    return valid;
}

// createSubmessageHeader: init msg to 4 bytes, write submessageId, flags octet
// (bit i set iff flags[i]), then addUshort(octetsToNextHeader).
// The flag loop for(uint i=7;i>=0;i--) has an always-true guard for unsigned;
// the intended result is flags |= BIT(i) for each set flag.
bool CDRMessageCreator::createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* smh,
                                                unsigned short octetsToNextHeader) {
    initCDRMsg(msg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
    bool valid = true;
    valid &= addOctet(msg, smh->submessageId);

    // Encode flags[0..7] into a single octet: bit i = flags[i]
    octet flagsOctet = 0;
    for (int i = 0; i < 8; i++) {
        if (smh->flags[i]) {
            flagsOctet |= (1 << i);
        }
    }
    valid &= addOctet(msg, flagsOctet);
    valid &= addUshort(msg, octetsToNextHeader);
    return valid;
}

} // namespace rtps
} // namespace moonds


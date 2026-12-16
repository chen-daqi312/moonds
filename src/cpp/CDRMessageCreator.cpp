// Copyright 2016 Proyectos y Sistemas de Mantenimiento SL (eProsima).
// Ported to moonds (C++ DDS layer).
//
// CDRMessageCreator implementation.
// Theory: CdrMessageBuffer.lean (S1-S16), RtpsHeaderEncoding.lean (H1-H13).

#include "eprosimartps/CDRMessageCreator.h"
#include "eprosimartps/rtps_error_codes.h"

#include <cstring>   // memcpy
#include <cstdlib>   // malloc / free

// ---------------------------------------------------------------------------
// DEFAULT_ENDIAN  (CdrMessageBuffer.lean S1)
// ---------------------------------------------------------------------------
// Preprocessor cascade: __LITTLE_ENDIAN__ → LITTLEEND, __BIG_ENDIAN__ → BIGEND,
// otherwise (gcc/Linux defines neither) → LITTLEEND.
// On x86-64 Linux with gcc, neither macro is defined, so DEFAULT_ENDIAN = LITTLEEND,
// matching the little-endian hosts moonds targets.
#if defined(__LITTLE_ENDIAN__)
static const Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#elif defined(__BIG_ENDIAN__)
static const Endianness_t DEFAULT_ENDIAN = BIGEND;
#else
// gcc / Linux: no endian macro → default to little-endian (S1).
static const Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#endif

// ---------------------------------------------------------------------------
// CDRMessageCreator::initCDRMsg  (CdrMessageBuffer.lean S3/S4)
// ---------------------------------------------------------------------------
// (re-)initialise msg: free any buffer we own, allocate `size` bytes, reset
// w_pos to 0, keep msg_endian unchanged.
// S3: initCDRMsg(msg, size) sets max_size=size, w_pos=0, keeps msg_endian.
// S4: initCDRMsg(msg)       is initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE).
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg, uint32_t size)
{
    if (msg->buffer != nullptr && !msg->wraps) {
        free(msg->buffer);
        msg->buffer = nullptr;
    }
    msg->buffer = static_cast<octet*>(malloc(size));
    if (msg->buffer == nullptr) {
        msg->max_size = 0;
        return false;
    }
    msg->max_size = size;
    msg->w_pos    = 0;
    msg->wraps    = false;
    // msg_endian is intentionally left unchanged (S3).
    return true;
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::addData  (CdrMessageBuffer.lean S5/S6)
// ---------------------------------------------------------------------------
// S5: throw ERR_CDRMESSAGE_BUFFER_FULL exactly when w_pos + length > max_size;
//     the message is left untouched on overflow (throw precedes memcpy).
// S6: on success, copy the bytes at w_pos and advance w_pos by length.
// S7: max_size and msg_endian are never altered.
void CDRMessageCreator::addData(CDRMessage_t* msg, const octet* data, uint32_t length)
{
    // S5/S16: written as `length > max_size - w_pos` so a huge length cannot
    // wrap the uint32 sum and slip past the check; w_pos <= max_size holds
    // before the call, so the subtraction never underflows.
    if (msg->w_pos > msg->max_size || length > msg->max_size - msg->w_pos) {
        throw ERR_CDRMESSAGE_BUFFER_FULL;
    }
    if (length == 0u) {
        return;            // nothing to copy; buffer/data may be null
    }
    // memmove: appendMsg(m, m) copies a buffer onto itself (S15).
    memmove(msg->buffer + msg->w_pos, data, length);
    msg->w_pos += length;
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::addDataReversed  (CdrMessageBuffer.lean S8)
// ---------------------------------------------------------------------------
// S8: same capacity check as addData; writes data[length-1-i] at position
//     w_pos+i (i = 0 … length-1), i.e. the bytes in reverse order.
void CDRMessageCreator::addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length)
{
    // S5/S16: written as `length > max_size - w_pos` so a huge length cannot
    // wrap the uint32 sum and slip past the check; w_pos <= max_size holds
    // before the call, so the subtraction never underflows.
    if (msg->w_pos > msg->max_size || length > msg->max_size - msg->w_pos) {
        throw ERR_CDRMESSAGE_BUFFER_FULL;
    }
    for (uint32_t i = 0; i < length; ++i) {
        msg->buffer[msg->w_pos + i] = data[length - 1u - i];
    }
    msg->w_pos += length;
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::addOctet  (CdrMessageBuffer.lean S9)
// ---------------------------------------------------------------------------
// S9: addOctet is addData of one byte.
void CDRMessageCreator::addOctet(CDRMessage_t* msg, octet o)
{
    addData(msg, &o, 1u);
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::addUshort  (CdrMessageBuffer.lean S11/S12)
// ---------------------------------------------------------------------------
// S11: low-then-high when msg_endian == DEFAULT_ENDIAN (native memcpy of 2
//      bytes); high-then-low otherwise.
// S12: the swapped branch uses two separate addData calls, so with exactly
//      one free byte it writes the high byte and then throws, whereas the
//      native branch writes nothing (single addData of 2 bytes → no partial
//      write).
void CDRMessageCreator::addUshort(CDRMessage_t* msg, uint16_t u)
{
    if (msg->msg_endian == DEFAULT_ENDIAN) {
        // Native path: lo byte first, hi byte second (little-endian machine).
        // Single addData → atomically zero or two bytes written.
        octet bytes[2] = {static_cast<octet>(u & 0xffu),
                          static_cast<octet>(u >> 8u)};
        addData(msg, bytes, 2u);
    } else {
        // Swapped path: high byte first, then low byte — two separate addData
        // calls so a partial write (high written, then throw) is possible.
        octet hi = static_cast<octet>(u >> 8u);
        octet lo = static_cast<octet>(u & 0xffu);
        addData(msg, &hi, 1u);   // may throw → lo never written
        addData(msg, &lo, 1u);
    }
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::addEntityId  (CdrMessageBuffer.lean S13)
// ---------------------------------------------------------------------------
// S13: for big-endian messages writes entityKey[0], entityKey[1], entityKey[2],
//      entityKind; for little-endian writes the exact reverse:
//      entityKind, entityKey[2], entityKey[1], entityKey[0].
void CDRMessageCreator::addEntityId(CDRMessage_t* msg, const EntityId_t* id)
{
    if (msg->msg_endian == BIGEND) {
        addOctet(msg, id->entityKey[0]);
        addOctet(msg, id->entityKey[1]);
        addOctet(msg, id->entityKey[2]);
        addOctet(msg, id->entityKind);
    } else {
        addOctet(msg, id->entityKind);
        addOctet(msg, id->entityKey[2]);
        addOctet(msg, id->entityKey[1]);
        addOctet(msg, id->entityKey[0]);
    }
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::addParameter  (CdrMessageBuffer.lean S14)
// ---------------------------------------------------------------------------
// S14: writes parameterId and length as ushorts, then `length` value bytes;
//      the value bytes are reversed when msg_endian ≠ DEFAULT_ENDIAN.
void CDRMessageCreator::addParameter(CDRMessage_t* msg, const Parameter_t* p)
{
    addUshort(msg, p->parameterId);
    addUshort(msg, p->length);
    if (msg->msg_endian == DEFAULT_ENDIAN) {
        addData(msg, p->value.data(), p->length);
    } else {
        addDataReversed(msg, p->value.data(), p->length);
    }
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::appendMsg  (CdrMessageBuffer.lean S15)
// ---------------------------------------------------------------------------
// S15: appendMsg(first, second) = addData(first, second.buffer, second.w_pos).
// Copies the first second->w_pos bytes of second into first; throws on overflow.
void CDRMessageCreator::appendMsg(CDRMessage_t* first, CDRMessage_t* second)
{
    addData(first, second->buffer, second->w_pos);
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::createHeader  (RtpsHeaderEncoding.lean H1-H6)
// ---------------------------------------------------------------------------
// H1: re-initialises msg to RTPSMESSAGE_HEADER_SIZE bytes, keeping msg_endian.
// H2: writes 'R','T','P','S', version.major, version.minor, vendorId[0],
//     vendorId[1], guidPrefix[0..11] — twenty octets in total.
// H3: magic = ASCII 0x52 0x54 0x50 0x53.
// H4: returns true when RTPSMESSAGE_HEADER_SIZE >= 20.
// H5: returns false and keeps the partial write when size < 20.
// H6: the header bytes do not depend on msg_endian (all octet-wise).
bool CDRMessageCreator::createHeader(CDRMessage_t* msg, Header_t* header)
{
    try {
        initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE);
        // Magic: 'R' 'T' 'P' 'S'  (H3)
        addOctet(msg, static_cast<octet>('R'));
        addOctet(msg, static_cast<octet>('T'));
        addOctet(msg, static_cast<octet>('P'));
        addOctet(msg, static_cast<octet>('S'));
        // Protocol version (H2)
        addOctet(msg, header->protocolVersion.major);
        addOctet(msg, header->protocolVersion.minor);
        // Vendor id (H2)
        addOctet(msg, header->vendorId.vendor[0]);
        addOctet(msg, header->vendorId.vendor[1]);
        // GUID prefix: 12 octets (H2)
        for (int i = 0; i < 12; ++i) {
            addOctet(msg, header->guidPrefix.value[i]);
        }
        return true;      // H4
    } catch (int) {
        return false;     // H5: overflow caught, partial write kept
    }
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::createSubmessageHeader  (RtpsHeaderEncoding.lean H7-H13)
// ---------------------------------------------------------------------------
// H7: re-initialises msg to RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, keeping endian.
// H8: writes submessageId octet, flags-byte octet, then submsgsize as ushort.
// H9: flags-byte has bit i set exactly when flags[i] is set → 8 flags readable.
// H10: flags-byte built by OR-ing BIT(i) for i = 7 down to 0 (the intended loop).
// H11: the source loop uses `uint i = 7; i >= 0; i--` which never exits
//      (unsigned wrap); we implement the INTENDED signed-int loop instead.
// H12: returns true iff RTPSMESSAGE_SUBMESSAGEHEADER_SIZE >= 4.
// H13: smh->submessageLength is NOT read; the wire size is `submsgsize`.
bool CDRMessageCreator::createSubmessageHeader(CDRMessage_t* msg,
                                               SubmessageHeader_t* smh,
                                               uint32_t submsgsize)
{
    try {
        initCDRMsg(msg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);

        // H10: build the flags octet by OR-ing BIT(i) for i = 7 down to 0.
        // Uses a signed int to avoid the unsigned-wrap bug described in H11.
        octet flags_octet = 0;
        for (int i = 7; i >= 0; --i) {
            if (smh->flags[i]) {
                flags_octet |= BIT(i);
            }
        }

        addOctet(msg, smh->submessageId);           // H8: id
        addOctet(msg, flags_octet);                 // H8: packed flags
        addUshort(msg, static_cast<uint16_t>(submsgsize)); // H8: size (H13: not smh->submessageLength)

        return true;    // H12
    } catch (int) {
        return false;   // H12: size < 4 → overflow caught
    }
}

// ---------------------------------------------------------------------------
// DataSubmessageEncoding.lean (D1-D15): createSubmessageData, createMessageData
// Inline definitions live in the header; include once here to compile them into
// this translation unit.
// ---------------------------------------------------------------------------
#include "submessages/DataSubMessage.hpp"

// ---------------------------------------------------------------------------
// CDRMessageCreator::CDRMessageCreator  (constructor)
// ---------------------------------------------------------------------------
CDRMessageCreator::CDRMessageCreator()
{
    // No instance state; all methods are static.
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::~CDRMessageCreator  (destructor)
// ---------------------------------------------------------------------------
CDRMessageCreator::~CDRMessageCreator()
{
    // No instance state to tear down.
}


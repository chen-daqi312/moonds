// Copyright 2016 Proyectos y Sistemas de Mantenimiento SL (eProsima).
// Ported to moonds (C++ DDS layer).
//
// RTPS message data model: CDRMessage_t, entity ids, parameters, headers.
// Modelled by RtpsMessageStructures.lean (R1-R10) and CdrMessageBuffer.lean (S1-S16).

#ifndef EPROSIMARTPS_RTPS_MESSAGES_H_
#define EPROSIMARTPS_RTPS_MESSAGES_H_

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "rtps_common.h"

#include <cstdlib>
#include <vector>

// ---------------------------------------------------------------------------
// CDRMessage_t  (CdrMessageBuffer.lean: S2-S6)
// ---------------------------------------------------------------------------
// A bounded, endianness-tagged byte buffer.
//   buffer    : allocated octet array (NULL until initCDRMsg is called)
//   w_pos     : next write position (0 after init)
//   max_size  : allocated capacity
//   msg_endian: endianness of the message being built
//   wraps     : true when buffer is owned externally (do not free on reinit)
typedef struct CDRMessage_t {
    octet*       buffer;
    uint32_t     w_pos;
    uint32_t     max_size;
    Endianness_t msg_endian;
    bool         wraps;      // if true, buffer is external — do not free

    // S2: default-constructed message: empty, no allocation, big-endian.
    CDRMessage_t()
        : buffer(nullptr), w_pos(0),
          max_size(RTPSMESSAGE_MAX_SIZE),
          msg_endian(BIGEND),
          wraps(false)
    {}

    ~CDRMessage_t() {
        if (!wraps && buffer != nullptr) {
            free(buffer);
        }
    }

    // Non-copyable (owns its buffer).
    CDRMessage_t(const CDRMessage_t&) = delete;
    CDRMessage_t& operator=(const CDRMessage_t&) = delete;

} CDRMessage_t;

// ---------------------------------------------------------------------------
// EntityId_t  (RtpsMessageStructures.lean: R10 reader/writer ids, CdrMessageBuffer.lean: S13)
// ---------------------------------------------------------------------------
typedef struct EntityId_t {
    octet entityKey[3];
    octet entityKind;

    EntityId_t() { entityKey[0] = entityKey[1] = entityKey[2] = 0; entityKind = 0; }
} EntityId_t;

// ---------------------------------------------------------------------------
// Parameter_t  (CdrMessageBuffer.lean: S14)
// ---------------------------------------------------------------------------
typedef struct Parameter_t {
    uint16_t           parameterId;
    uint16_t           length;
    std::vector<octet> value;   // owns its `length` octets (R10: value is a byte list)

    Parameter_t() : parameterId(0), length(0) {}

    // Sets value and length together so they cannot disagree.
    void setValue(const octet* bytes, uint16_t n) {
        value.assign(bytes, bytes + n);
        length = n;
    }
} Parameter_t;

// ---------------------------------------------------------------------------
// Header_t  (RtpsMessageStructures.lean: R1-R4)
// ---------------------------------------------------------------------------
// 20 octets on the wire: 4 magic + 2 version + 2 vendor-id + 12 GUID prefix.
typedef struct Header_t {
    ProtocolVersion_t protocolVersion;
    VendorId_t        vendorId;
    GuidPrefix_t      guidPrefix;

    // R2: default-constructed header uses PROTOCOLVERSION / VENDORID_UNKNOWN /
    //     GUIDPREFIX_UNKNOWN (from rtps_common.h).
    Header_t()
        : protocolVersion(PROTOCOLVERSION),
          vendorId(VENDORID_UNKNOWN),
          guidPrefix(GUIDPREFIX_UNKNOWN)
    {}
} Header_t;

// ---------------------------------------------------------------------------
// SubmessageKind  (RtpsMessageStructures.lean: R5-R8)
// ---------------------------------------------------------------------------
typedef enum SubmessageKind {
    PAD             = 0x01,
    ACKNACK         = 0x06,
    HEARTBEAT       = 0x07,
    GAP             = 0x08,
    INFO_TS         = 0x09,
    INFO_SRC        = 0x0c,
    INFO_REPLY_IP4  = 0x0d,
    INFO_DST        = 0x0e,
    INFO_REPLY      = 0x0f,
    NACK_FRAG       = 0x12,
    HEARTBEAT_FRAG  = 0x13,
    DATA            = 0x15,
    DATA_FRAG       = 0x16
} SubmessageKind;

// R5: the DATA id carried by every DataSubM_t header is 0x15 (DATA_FRAG is 0x16).
static_assert(DATA == 0x15, "R5: DATA submessage id must be 0x15");
static_assert(DATA_FRAG == 0x16, "R5: DATA_FRAG submessage id must be 0x16");
// R8: every id fits in one octet (all below 0x17).
static_assert(PAD < 0x17 && ACKNACK < 0x17 && HEARTBEAT < 0x17 && GAP < 0x17 &&
              INFO_TS < 0x17 && INFO_SRC < 0x17 && INFO_REPLY_IP4 < 0x17 &&
              INFO_DST < 0x17 && INFO_REPLY < 0x17 && NACK_FRAG < 0x17 &&
              HEARTBEAT_FRAG < 0x17 && DATA < 0x17 && DATA_FRAG < 0x17,
              "R8: every submessage id must fit in one octet");

// ---------------------------------------------------------------------------
// SubmessageHeader_t  (RtpsMessageStructures.lean: R9)
// ---------------------------------------------------------------------------
// 4 octets: submessageId (1) | flags-byte (1) | submessageLength (2).
typedef struct SubmessageHeader_t {
    octet    submessageId;      // SubmessageKind cast to uint8_t
    bool     flags[8];          // flags[0] = LSB (endianness flag for DATA)
    uint16_t submessageLength;

    SubmessageHeader_t()
        : submessageId(0), submessageLength(0)
    {
        memset(flags, 0, sizeof(flags));
    }
} SubmessageHeader_t;

// ---------------------------------------------------------------------------
// SerializedPayload_t  (RtpsMessageStructures.lean: R10 — bytes plus 16-bit length)
// ---------------------------------------------------------------------------
typedef struct SerializedPayload_t {
    uint16_t           length;
    std::vector<octet> data;    // owned copy of the payload octets

    SerializedPayload_t() : length(0) {}

    void setData(const octet* bytes, uint16_t n) {
        data.assign(bytes, bytes + n);
        length = n;
    }
} SerializedPayload_t;

// ---------------------------------------------------------------------------
// DataSubM_t  (RtpsMessageStructures.lean: R10)
// ---------------------------------------------------------------------------
// A DATA submessage: its submessage header, the reader and writer entity ids,
// the inline-QoS parameters in wire order, and the serialized payload.
// All five parts are held by value, so a DataSubM_t never refers to storage
// owned by its caller.
typedef struct DataSubM_t {
    SubmessageHeader_t       SubmessageHeader;
    EntityId_t               readerId;
    EntityId_t               writerId;
    std::vector<Parameter_t> inlineQos;          // order is significant
    SerializedPayload_t      serializedPayload;

    DataSubM_t() {}
} DataSubM_t;

#endif /* EPROSIMARTPS_RTPS_MESSAGES_H_ */


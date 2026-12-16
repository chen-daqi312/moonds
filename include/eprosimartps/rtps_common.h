// Copyright 2016 Proyectos y Sistemas de Mantenimiento SL (eProsima).
// Ported to moonds (C++ DDS layer).
//
// Common types, constants and default values used by the RTPS message layer.

#ifndef EPROSIMARTPS_RTPS_COMMON_H_
#define EPROSIMARTPS_RTPS_COMMON_H_

#include <stdint.h>
#include <string.h>

// ---------------------------------------------------------------------------
// Primitive alias
// ---------------------------------------------------------------------------
typedef unsigned char octet;

// ---------------------------------------------------------------------------
// Endianness
// ---------------------------------------------------------------------------
typedef uint8_t Endianness_t;

#define BIGEND    ((Endianness_t)0x00)
#define LITTLEEND ((Endianness_t)0x01)

// ---------------------------------------------------------------------------
// Message size constants (from rtps_common.h of eprosimartps 1.5.x)
// ---------------------------------------------------------------------------

// Maximum wire-level RTPS message.
#ifndef RTPSMESSAGE_MAX_SIZE   // overridable: D6/D14 are tested with smaller sizes
#define RTPSMESSAGE_MAX_SIZE 65536u
#endif

// RTPS fixed header occupies exactly 20 octets
// (4-byte magic + 2-byte version + 2-byte vendor-id + 12-byte GUID prefix).
#ifndef RTPSMESSAGE_HEADER_SIZE   // overridable: H5/H12 are tested with smaller sizes
#define RTPSMESSAGE_HEADER_SIZE 20u
#endif

// Every submessage starts with a 4-octet submessage header
// (1-byte id + 1-byte flags + 2-byte submessage-length).
#ifndef RTPSMESSAGE_SUBMESSAGEHEADER_SIZE   // overridable: H5/H12 are tested with smaller sizes
#define RTPSMESSAGE_SUBMESSAGEHEADER_SIZE 4u
#endif

// Offset from the first octet after the submessage header to the inline-QoS
// block of a DATA submessage (extra-flags ushort + octetsToInlineQos ushort = 4).
#define RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG ((uint16_t)4)

// PID used to terminate an inline-QoS parameter list.
#define PID_SENTINEL ((uint16_t)0xffff)

// BIT helper used by the flags-octet loop in createSubmessageHeader.
#define BIT(i) ((octet)(1u << (i)))

// ---------------------------------------------------------------------------
// Protocol version and vendor
// ---------------------------------------------------------------------------
// Plain aggregates (no user-defined constructors) so brace-init works in C++11/14.
typedef struct ProtocolVersion_t {
    uint8_t major;
    uint8_t minor;
} ProtocolVersion_t;

typedef struct VendorId_t {
    uint8_t vendor[2];
} VendorId_t;

typedef struct GuidPrefix_t {
    uint8_t value[12];
} GuidPrefix_t;

// PROTOCOLVERSION used in default-constructed Header_t.
static const ProtocolVersion_t PROTOCOLVERSION    = {2u, 1u};

// VENDORID_UNKNOWN: two zero octets.
static const VendorId_t VENDORID_UNKNOWN = {{0x00u, 0x00u}};

// GUIDPREFIX_UNKNOWN: twelve zero octets.
static const GuidPrefix_t GUIDPREFIX_UNKNOWN = {{0u,0u,0u,0u,0u,0u,0u,0u,0u,0u,0u,0u}};

#endif /* EPROSIMARTPS_RTPS_COMMON_H_ */


// moonds — RTPS error code macros.
// Clean-room; values follow the reference rtps_error_codes.h at 619d4e9233eb.
#pragma once

/** Returned when a CDRMessage write would exceed the buffer capacity. */
#define ERR_CDRMESSAGE_BUFFER_FULL 0x01

/** Returned when the incoming byte stream is shorter than a valid RTPS header. */
#define ERR_MESSAGE_TOO_SHORT 201

/** Returned when the message does not carry the RTPS protocol identifier. */
#define ERR_MESSAGE_NOT_RTPS 202

/** Returned when the RTPS header carries a protocol version this receiver does not support. */
#define ERR_MESSAGE_VERSION_UNSUPPORTED 203

/** Returned when fewer than 4 bytes remain for a submessage header. */
#define ERR_SUBMSGHEADER_TOO_SHORT 204

/** Returned when the submessage length field points past the end of the message buffer. */
#define ERR_SUBMSG_LENGTH_INVALID 205

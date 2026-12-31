// moonds - RTPS error code macros.
// Clean-room port of eprosimartps/common/rtps_error_codes.h (reference at 43aeed6f680a).
// ERR_CDRMESSAGE_BUFFER_FULL=101  ERR_MESSAGE_TOO_SHORT=201..ERR_SUBMSG_LENGTH_INVALID=205
// ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE=301
#pragma once

/** Returned when a CDRMessage write would exceed the buffer capacity. */
#define ERR_CDRMESSAGE_BUFFER_FULL 101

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

/** Returned by a Participant when an endpoint of the wrong kind (reader vs writer) is given to it. */
#define ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE 301

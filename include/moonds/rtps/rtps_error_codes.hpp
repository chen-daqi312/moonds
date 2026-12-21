// moonds — RTPS error codes.
// Mirrors include/eprosimartps/rtps_error_codes.h from the eProsima reference
// (eProsima Fast-RTPS 1.5.x, commit 0983523d4ebe).
// ERR_CDRMESSAGE_BUFFER_FULL is returned (or thrown as CDRMessageError::code())
// whenever a bounded append would exceed CDRMessage_t::max_size.
#pragma once

#define ERR_CDRMESSAGE_BUFFER_FULL 101


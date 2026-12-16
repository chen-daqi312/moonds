// Copyright 2016 Proyectos y Sistemas de Mantenimiento SL (eProsima).
// Ported to moonds (C++ DDS layer).
//
// RTPS error codes thrown as C++ int exceptions by the CDR message writers.

#ifndef EPROSIMARTPS_RTPS_ERROR_CODES_H_
#define EPROSIMARTPS_RTPS_ERROR_CODES_H_

// Thrown (as int) by CDRMessageCreator writers when the buffer has no room.
// Caught by createHeader / createSubmessageHeader, which return false on catch.
#define ERR_CDRMESSAGE_BUFFER_FULL 10

// Generic write error (unused in this translation unit but kept for completeness).
#define ERR_WRITER_INCORRECT_DATATYPE  20
#define ERR_READER_INCORRECT_DATATYPE  21

#endif /* EPROSIMARTPS_RTPS_ERROR_CODES_H_ */


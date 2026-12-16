#ifndef MOONDS_RTPS_MESSAGES_H
#define MOONDS_RTPS_MESSAGES_H

#include "rtps_common.h"
#include <cstdlib>
#include <cstring>

namespace moonds {
namespace rtps {

#define RTPSMESSAGE_MAX_SIZE 65536
#define RTPSMESSAGE_HEADER_SIZE 20
#define RTPSMESSAGE_SUBMESSAGEHEADER_SIZE 4
#define RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG 12
#define PID_SENTINEL 0x0001

struct CDRMessage_t {
    octet* buffer;
    uint32_t max_size;
    uint32_t w_pos;
    Endianness_t msg_endian;

    CDRMessage_t() : buffer(nullptr), max_size(0), w_pos(0), msg_endian(DEFAULT_ENDIAN) {}
    ~CDRMessage_t() { if (buffer) free(buffer); }
};

struct Header_t {
    ProtocolVersion_t version;
    VendorId_t vendorId;
    GuidPrefix_t guidPrefix;
    Header_t() { memset(guidPrefix, 0, 12); }
};

struct SubmessageHeader_t {
    octet submessageId;
    bool flags[8];
    uint16_t submessageLength;

    SubmessageHeader_t() : submessageId(0), submessageLength(0) {
        memset(flags, 0, sizeof(flags));
    }
};

struct Parameter_t {
    uint16_t parameterId;
    uint16_t length;
    octet value[128];
    Parameter_t() : parameterId(0), length(0) { memset(value, 0, 128); }
};

} // namespace rtps
} // namespace moonds

#endif // MOONDS_RTPS_MESSAGES_H


// moonds — RTPS submessage kind enumeration.
// Enumerates the submessage IDs defined in DDSI-RTPS 2.x (Table 8.15).
// All integer values are taken from the protocol specification.
#pragma once

#include <cstdint>

namespace moonds {
namespace rtps {

// SubmessageKind: identifies the type of an RTPS submessage (8-bit wire id).
enum SubmessageKind : std::uint8_t {
    PAD              = 0x01,
    ACKNACK          = 0x06,
    HEARTBEAT        = 0x07,
    GAP              = 0x08,
    INFO_TS          = 0x09,
    INFO_SRC         = 0x0C,
    INFO_REPLY_IP4   = 0x0D,
    INFO_DST         = 0x0E,
    INFO_REPLY       = 0x0F,
    NACK_FRAG        = 0x12,
    HEARTBEAT_FRAG   = 0x13,
    DATA             = 0x15,
    DATA_FRAG        = 0x16,
};

}  // namespace rtps
}  // namespace moonds


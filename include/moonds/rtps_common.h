#ifndef MOONDS_RTPS_COMMON_H
#define MOONDS_RTPS_COMMON_H

#include <cstdint>
#include <cstring>
#include <vector>

namespace moonds {
namespace rtps {

typedef uint8_t octet;

enum Endianness_t {
    BIGEND = 0x1,
    LITTLEEND = 0x0
};

#if defined(__LITTLE_ENDIAN__)
  static const Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#elif defined(__BIG_ENDIAN__)
  static const Endianness_t DEFAULT_ENDIAN = BIGEND;
#else
  static const Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#endif

struct EntityId_t {
    octet value[4];
    EntityId_t() { memset(value, 0, 4); }
    EntityId_t(octet k0, octet k1, octet k2, octet kind) {
        value[0] = k0; value[1] = k1; value[2] = k2; value[3] = kind;
    }
};

typedef octet GuidPrefix_t[12];

struct ProtocolVersion_t {
    octet m_major;
    octet m_minor;
    ProtocolVersion_t() : m_major(2), m_minor(1) {}
    ProtocolVersion_t(octet maj, octet min) : m_major(maj), m_minor(min) {}
};

struct VendorId_t {
    octet value[2];
    VendorId_t() { value[0] = 0; value[1] = 0; }
    VendorId_t(octet a, octet b) { value[0] = a; value[1] = b; }
};

} // namespace rtps
} // namespace moonds

#endif // MOONDS_RTPS_COMMON_H


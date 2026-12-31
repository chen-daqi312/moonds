// Unit u2689cc8e8f — CdrMessageCreatorImpl.lean § default endianness.
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "moonds/rtps/rtps_messages.hpp"

using namespace moonds::rtps;

// default_endian_little: __LITTLE_ENDIAN__ defined ⇒ LITTLEEND, whatever __BIG_ENDIAN__ is.
static_assert(defaultEndianFor(true, false).defined && defaultEndianFor(true, false).value == LITTLEEND, "");
static_assert(defaultEndianFor(true, true).defined && defaultEndianFor(true, true).value == LITTLEEND, "");
// default_endian_big: only __BIG_ENDIAN__ defined ⇒ BIGEND.
static_assert(defaultEndianFor(false, true).defined && defaultEndianFor(false, true).value == BIGEND, "");
// default_endian_undefined: neither macro ⇒ no value.
static_assert(!defaultEndianFor(false, false).defined, "");

int main() {
    // The constant moonds uses matches the host's actual byte order.
    const uint16_t probe = 1;
    octet first = 0;
    std::memcpy(&first, &probe, 1);
    const Endianness_t host = first == 1 ? LITTLEEND : BIGEND;
    if (DEFAULT_ENDIAN != host) { std::printf("FAIL DEFAULT_ENDIAN != host order\n"); return EXIT_FAILURE; }
#if defined(__LITTLE_ENDIAN__)
    if (DEFAULT_ENDIAN != LITTLEEND) { std::printf("FAIL __LITTLE_ENDIAN__ => LITTLEEND\n"); return EXIT_FAILURE; }
#elif defined(__BIG_ENDIAN__)
    if (DEFAULT_ENDIAN != BIGEND) { std::printf("FAIL __BIG_ENDIAN__ => BIGEND\n"); return EXIT_FAILURE; }
#endif
    std::printf("test_u2689cc8e8f_default_endian: all checks passed\n");
    return EXIT_SUCCESS;
}

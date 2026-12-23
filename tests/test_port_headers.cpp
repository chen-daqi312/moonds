// tests/test_port_headers.cpp — compilation and spot-checks for unit p12367bd886 port-mapped headers.
// Verifies: colors.h (15 macros), version.h (4 macros), rtps_error_codes.h (1 macro),
// and Endianness_t from rtps/rtps_messages.hpp.
#include "moonds/colors.h"
#include "moonds/version.h"
#include "moonds/rtps_error_codes.h"
#include "moonds/rtps/rtps_messages.hpp"
#include <cassert>
#include <cstring>

// --- version ---------------------------------------------------------------
static_assert(VERSION_MAJOR == 1, "VERSION_MAJOR must be 1");
static_assert(VERSION_MINOR == 5, "VERSION_MINOR must be 5");
static_assert(VERSION_RELEA == 0, "VERSION_RELEA must be 0");

// --- error codes -----------------------------------------------------------
static_assert(ERR_CDRMESSAGE_BUFFER_FULL != 0, "ERR_CDRMESSAGE_BUFFER_FULL must be nonzero");

int main() {
    // version string
    assert(std::strcmp(VERSION_STR, "1.5.0") == 0);

    // All 15 color macros compile as adjacent string literals.
    const char *s = DEF BRIGHT
                    RED GREEN YELLOW BLUE MAGENTA CYAN WHITE
                    B_RED B_GREEN B_YELLOW B_BLUE B_MAGENTA B_WHITE;
    (void)s;

    // Endianness_t (rtps_all.h → rtps_messages.hpp).
    moonds::rtps::Endianness_t e = moonds::rtps::LITTLEEND;
    (void)e;

    return 0;
}

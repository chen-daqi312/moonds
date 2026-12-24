// tests/test_port_headers.cpp — unit p12367bd886: every one of the 21 port-mapped definitions
// (.einsteinOS/port/p12367bd886.tsv) is checked by value. Uses CHECK (tests/check.hpp), not
// assert, so the checks still run in the Release build the unit's build.sh configures.
#include "moonds/colors.h"
#include "moonds/version.h"
#include "moonds/rtps_error_codes.h"
#include "moonds/rtps/rtps_messages.hpp"
#include "check.hpp"
#include <cstring>
#include <string>
#include <type_traits>

// version.h: numeric macros are integral constant expressions.
static_assert(VERSION_MAJOR == 1, "VERSION_MAJOR");
static_assert(VERSION_MINOR == 5, "VERSION_MINOR");
static_assert(VERSION_RELEA == 0, "VERSION_RELEA");
// rtps_error_codes.h: the code is a nonzero integral constant.
static_assert(ERR_CDRMESSAGE_BUFFER_FULL != 0, "ERR_CDRMESSAGE_BUFFER_FULL");
// rtps_all.h → rtps_messages.hpp: Endianness_t is a one-octet enum with two distinct orders.
static_assert(std::is_enum<moonds::rtps::Endianness_t>::value, "Endianness_t is an enum");
static_assert(sizeof(moonds::rtps::Endianness_t) == 1, "Endianness_t is one octet");
static_assert(moonds::rtps::BIGEND != moonds::rtps::LITTLEEND, "two distinct byte orders");

static bool is_sgr(const char* s, const char* params) {
    return std::string(s) == std::string("\x1b[") + params + "m";
}

int main() {
    // eprosimartps_version.h → version.h
    CHECK(std::strcmp(VERSION_STR, "1.5.0") == 0);
    CHECK(std::to_string(VERSION_MAJOR) + "." + std::to_string(VERSION_MINOR) + "." +
          std::to_string(VERSION_RELEA) == VERSION_STR);

    // colors.h: each macro is the ANSI SGR sequence for its colour.
    CHECK(is_sgr(DEF, "0"));
    CHECK(is_sgr(BRIGHT, "1"));
    CHECK(is_sgr(RED, "0;31"));     CHECK(is_sgr(B_RED, "1;31"));
    CHECK(is_sgr(GREEN, "0;32"));   CHECK(is_sgr(B_GREEN, "1;32"));
    CHECK(is_sgr(YELLOW, "0;33"));  CHECK(is_sgr(B_YELLOW, "1;33"));
    CHECK(is_sgr(BLUE, "0;34"));    CHECK(is_sgr(B_BLUE, "1;34"));
    CHECK(is_sgr(MAGENTA, "0;35")); CHECK(is_sgr(B_MAGENTA, "1;35"));
    CHECK(is_sgr(CYAN, "0;36"));
    CHECK(is_sgr(WHITE, "0;37"));   CHECK(is_sgr(B_WHITE, "1;37"));
    // the macros are string literals and concatenate as such (e.g. B_RED "text" DEF).
    CHECK(std::string(B_RED "x" DEF) == "\x1b[1;31mx\x1b[0m");

    // rtps_error_codes.h
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 0x01);

    // rtps_all.h → Endianness_t: the default order is one of the two and matches the host.
    using moonds::rtps::Endianness_t;
    const unsigned int one = 1;
    const bool host_little = *reinterpret_cast<const unsigned char*>(&one) == 1;
    CHECK(moonds::rtps::DEFAULT_ENDIAN == (host_little ? moonds::rtps::LITTLEEND : moonds::rtps::BIGEND));

    DONE();
}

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
static_assert(VERSION_MAJOR == 0, "VERSION_MAJOR");
static_assert(VERSION_MINOR == 0, "VERSION_MINOR");
static_assert(VERSION_RELEA == 1, "VERSION_RELEA");
// rtps_error_codes.h: the code is a nonzero integral constant.
static_assert(ERR_CDRMESSAGE_BUFFER_FULL == 101, "ERR_CDRMESSAGE_BUFFER_FULL");
// rtps_all.h → rtps_messages.hpp: Endianness_t is a one-octet enum with two distinct orders.
static_assert(std::is_enum<moonds::rtps::Endianness_t>::value, "Endianness_t is an enum");
static_assert(sizeof(moonds::rtps::Endianness_t) == 1, "Endianness_t is one octet");
static_assert(moonds::rtps::BIGEND == 1 && moonds::rtps::LITTLEEND == 0, "BIGEND=0x1, LITTLEEND=0x0");

// Byte-length guards for colour macros — these encode the reference ESC[3Xm / ESC[3X;1m
// format precisely and would have caught the previous ESC[0;3Xm / ESC[1;3Xm regression.
// sizeof includes the NUL terminator.  ESC '[' params 'm' NUL.
// DEF = ESC[m          → 3 bytes + NUL = 4
static_assert(sizeof(DEF)      == 4, "DEF must be ESC[m (3 bytes)");
// BRIGHT = ESC[1m      → 4 bytes + NUL = 5
static_assert(sizeof(BRIGHT)   == 5, "BRIGHT must be ESC[1m (4 bytes)");
// plain colours ESC[3Xm → 5 bytes + NUL = 6
static_assert(sizeof(RED)      == 6, "RED must be ESC[31m (5 bytes)");
static_assert(sizeof(GREEN)    == 6, "GREEN must be ESC[32m (5 bytes)");
static_assert(sizeof(YELLOW)   == 6, "YELLOW must be ESC[33m (5 bytes)");
static_assert(sizeof(BLUE)     == 6, "BLUE must be ESC[34m (5 bytes)");
static_assert(sizeof(MAGENTA)  == 6, "MAGENTA must be ESC[35m (5 bytes)");
static_assert(sizeof(CYAN)     == 6, "CYAN must be ESC[36m (5 bytes)");
static_assert(sizeof(WHITE)    == 6, "WHITE must be ESC[37m (5 bytes)");
// bold colours ESC[3X;1m → 7 bytes + NUL = 8
static_assert(sizeof(B_RED)    == 8, "B_RED must be ESC[31;1m (7 bytes)");
static_assert(sizeof(B_GREEN)  == 8, "B_GREEN must be ESC[32;1m (7 bytes)");
static_assert(sizeof(B_YELLOW) == 8, "B_YELLOW must be ESC[33;1m (7 bytes)");
static_assert(sizeof(B_BLUE)   == 8, "B_BLUE must be ESC[34;1m (7 bytes)");
static_assert(sizeof(B_MAGENTA)== 8, "B_MAGENTA must be ESC[35;1m (7 bytes)");
static_assert(sizeof(B_WHITE)  == 8, "B_WHITE must be ESC[37;1m (7 bytes)");

static bool is_sgr(const char* s, const char* params) {
    return std::string(s) == std::string("\x1b[") + params + "m";
}

int main() {
    // eprosimartps_version.h → version.h
    CHECK(std::strcmp(VERSION_STR, "0.0.1") == 0);
    CHECK(std::to_string(VERSION_MAJOR) + "." + std::to_string(VERSION_MINOR) + "." +
          std::to_string(VERSION_RELEA) == VERSION_STR);

    // colors.h: each macro is the ANSI SGR sequence for its colour.
    CHECK(is_sgr(DEF, ""));
    CHECK(is_sgr(BRIGHT, "1"));
    CHECK(is_sgr(RED, "31"));     CHECK(is_sgr(B_RED, "31;1"));
    CHECK(is_sgr(GREEN, "32"));   CHECK(is_sgr(B_GREEN, "32;1"));
    CHECK(is_sgr(YELLOW, "33"));  CHECK(is_sgr(B_YELLOW, "33;1"));
    CHECK(is_sgr(BLUE, "34"));    CHECK(is_sgr(B_BLUE, "34;1"));
    CHECK(is_sgr(MAGENTA, "35")); CHECK(is_sgr(B_MAGENTA, "35;1"));
    CHECK(is_sgr(CYAN, "36"));
    CHECK(is_sgr(WHITE, "37"));   CHECK(is_sgr(B_WHITE, "37;1"));
    // the macros are string literals and concatenate as such (e.g. B_RED "text" DEF).
    CHECK(std::string(B_RED "x" DEF) == "\x1b[31;1mx\x1b[m");

    // rtps_error_codes.h
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);

    // rtps_all.h → Endianness_t: the default order is one of the two and matches the host.
    using moonds::rtps::Endianness_t;
    const unsigned int one = 1;
    const bool host_little = *reinterpret_cast<const unsigned char*>(&one) == 1;
    CHECK(moonds::rtps::DEFAULT_ENDIAN == (host_little ? moonds::rtps::LITTLEEND : moonds::rtps::BIGEND));

    DONE();
}

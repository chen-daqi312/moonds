// tests/test_p828a0867bd_port.cpp — unit p828a0867bd: one check per row of .einsteinOS/port/p828a0867bd.tsv.
// CHECK (tests/check.hpp), not assert, so the checks run in the Release build.
#include "moonds/colors.h"
#include "moonds/rtps_error_codes.h"
#include "moonds/rtps/rtps_messages.hpp"
#include "check.hpp"
#include <string>
#include <type_traits>

// colors.h macros are ESC '[' params 'm'.
static bool is_sgr(const char* s, const char* params) {
    return std::string(s) == std::string("\x1b[") + params + "m";
}

int main() {
    using namespace moonds::rtps;

    // colors.h (15 rows): reset, bright, plain foregrounds 31..37, bold foregrounds "<colour>;1".
    CHECK(is_sgr(DEF, ""));
    CHECK(is_sgr(BRIGHT, "1"));
    CHECK(is_sgr(RED, "31"));
    CHECK(is_sgr(GREEN, "32"));
    CHECK(is_sgr(YELLOW, "33"));
    CHECK(is_sgr(BLUE, "34"));
    CHECK(is_sgr(MAGENTA, "35"));
    CHECK(is_sgr(CYAN, "36"));
    CHECK(is_sgr(WHITE, "37"));
    CHECK(is_sgr(B_RED, "31;1"));
    CHECK(is_sgr(B_GREEN, "32;1"));
    CHECK(is_sgr(B_YELLOW, "33;1"));
    CHECK(is_sgr(B_BLUE, "34;1"));
    CHECK(is_sgr(B_MAGENTA, "35;1"));
    CHECK(is_sgr(B_WHITE, "37;1"));

    // rtps_all.h (1 row): Endianness_t is an enum with two distinct byte orders,
    // and the host default is one of them.
    CHECK(std::is_enum<Endianness_t>::value);
    CHECK(BIGEND != LITTLEEND);
    CHECK(DEFAULT_ENDIAN == BIGEND || DEFAULT_ENDIAN == LITTLEEND);

    // rtps_error_codes.h (6 rows): buffer error 101, receive errors 201..205.
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);

    DONE();
}

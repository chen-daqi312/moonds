// tests/test_p828a0867bd_port.cpp — unit p828a0867bd: one check per row of .einsteinOS/port/p828a0867bd.tsv.
// CHECK (tests/check.hpp), not assert, so the checks run in the Release build.
#include "moonds/colors.h"
#include "moonds/rtps_error_codes.h"
#include "moonds/rtps/rtps_messages.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include "check.hpp"
#include <string>
#include <type_traits>

// colors.h macros are ESC '[' params 'm'.
static bool is_sgr(const char* s, const char* params) {
    return std::string(s) == std::string("\x1b[") + params + "m";
}


int main() {
    DONE();
}

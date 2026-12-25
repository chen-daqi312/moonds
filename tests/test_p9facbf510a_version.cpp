// Unit p9facbf510a: the four macros of the reference eprosimartps_version.h,
// ported to include/moonds/version.h. One check per port-table line.
#include "moonds/version.h"
#include "check.hpp"
#include <cstring>
#include <string>

// VERSION_MAJOR maps include/eprosimartps/eprosimartps_version.h VERSION_MAJOR
static_assert(VERSION_MAJOR == 0, "VERSION_MAJOR must be 0");
// VERSION_MINOR maps include/eprosimartps/eprosimartps_version.h VERSION_MINOR
static_assert(VERSION_MINOR == 0, "VERSION_MINOR must be 0");
// VERSION_RELEA maps include/eprosimartps/eprosimartps_version.h VERSION_RELEA
static_assert(VERSION_RELEA == 1, "VERSION_RELEA must be 1");
// VERSION_STR maps include/eprosimartps/eprosimartps_version.h VERSION_STR
static_assert(sizeof("v" VERSION_STR) == sizeof("v0.0.1"),
              "VERSION_STR must be a string literal \"0.0.1\"");

int main() {
    CHECK(std::strcmp(VERSION_STR, "0.0.1") == 0);
    const std::string joined = std::to_string(VERSION_MAJOR) + "." +
                               std::to_string(VERSION_MINOR) + "." +
                               std::to_string(VERSION_RELEA);
    CHECK(joined == VERSION_STR);
    DONE();
}

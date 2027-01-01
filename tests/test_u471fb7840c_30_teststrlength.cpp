// u471fb7840c · definition 30/36: TESTSTRLENGTH (utils/pcTests/ParticipantTest/ParticipantTest.cpp)
// u471fb7840c · ParticipantTest.cpp TESTSTRLENGTH: report lines pad to 50 columns before OK/FAILED.
#include "ParticipantTest.hpp"
#include "u471fb7840c_check.hpp"
using namespace moonds::pctest;
int main() {
    CHECK(format_result("abc", true) == std::string("abc") + std::string(47, '.') + " OK");
    CHECK(format_result("abc", false).size() == 50 + 7);
    const std::string longer(60, 'x');
    CHECK(format_result(longer, true) == longer + " OK");  // never truncated
    U471F_DONE();
}

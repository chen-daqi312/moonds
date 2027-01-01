// u9281ff1ed4 · ParticipantTest.cpp TESTSTRLENGTH: report lines pad to 50 columns before OK/FAILED.
#include "ParticipantTest.hpp"
#include "u9281ff1ed4_check.hpp"
using namespace moonds::pctest;
int main() {
    CHECK(format_result("abc", true) == std::string("abc") + std::string(47, '.') + " OK");
    CHECK(format_result("abc", false).size() == 50 + 7);
    const std::string longer(60, 'x');
    CHECK(format_result(longer, true) == longer + " OK");  // never truncated
    U9281_DONE();
}

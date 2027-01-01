// u9281ff1ed4 · ParticipantTest.cpp print_detail_1 / print_detail_2: level 1 on, level 2 off.
#include "ParticipantTest.hpp"
#include "u9281ff1ed4_check.hpp"
using namespace moonds::pctest;
int main() {
    CHECK(print_detail_1 == true);
    CHECK(print_detail_2 == false);
    U9281_DONE();
}

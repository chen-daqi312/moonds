// u471fb7840c · definition 33/36: print_detail_1 (utils/pcTests/ParticipantTest/ParticipantTest.cpp)
// u471fb7840c · ParticipantTest.cpp print_detail_1 / print_detail_2: level 1 on, level 2 off.
#include "ParticipantTest.hpp"
#include "u471fb7840c_check.hpp"
using namespace moonds::pctest;
int main() {
    CHECK(print_detail_1 == true);
    CHECK(print_detail_2 == false);
    U471F_DONE();
}

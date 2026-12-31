#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(INFO_TS == SUBMSG_INFO_TS); CHECK(static_cast<int>(INFO_TS) == 0x09);
    DONE();
}

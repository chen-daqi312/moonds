#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(ACKNACK == SUBMSG_ACKNACK); CHECK(static_cast<int>(ACKNACK) == 0x06);
    DONE();
}

#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(GAP == SUBMSG_GAP); CHECK(static_cast<int>(GAP) == 0x08);
    DONE();
}

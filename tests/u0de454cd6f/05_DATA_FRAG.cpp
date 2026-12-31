#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(DATA_FRAG == SUBMSG_DATA_FRAG); CHECK(static_cast<int>(DATA_FRAG) == 0x16);
    DONE();
}

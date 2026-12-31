#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(INFO_DST == SUBMSG_INFO_DST); CHECK(static_cast<int>(INFO_DST) == 0x0e);
    DONE();
}

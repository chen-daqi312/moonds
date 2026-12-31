#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(INFO_REPLY == SUBMSG_INFO_REPLY); CHECK(static_cast<int>(INFO_REPLY) == 0x0f);
    DONE();
}

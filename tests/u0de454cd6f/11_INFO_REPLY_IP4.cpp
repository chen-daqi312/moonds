#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(INFO_REPLY_IP4 == SUBMSG_INFO_REPLY_IP4); CHECK(static_cast<int>(INFO_REPLY_IP4) == 0x0d);
    DONE();
}

#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(INFO_SRC == SUBMSG_INFO_SRC); CHECK(static_cast<int>(INFO_SRC) == 0x0c);
    DONE();
}

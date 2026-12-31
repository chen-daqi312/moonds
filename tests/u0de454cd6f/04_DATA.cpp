#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(DATA == SUBMSG_DATA); CHECK(static_cast<int>(DATA) == 0x15);
    DONE();
}

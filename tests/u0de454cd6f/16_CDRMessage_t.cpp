#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessage_t m; CHECK(m.max_size == 2048 && m.w_pos == 0 && m.length == 0 && m.buffer.empty());
    CDRMessage_t n(64); CHECK(n.max_size == 64);
    CHECK(m.dtorFrees() == 0); n.buffer.push_back(1); CHECK(n.dtorFrees() == 1);
    DONE();
}

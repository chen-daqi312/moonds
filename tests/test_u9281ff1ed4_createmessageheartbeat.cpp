#include "u9281ff1ed4_submsg.hpp"
using namespace u9281;
int main() {
    // With at least 52 octets of room the message is exactly 52 octets.
    SubmsgHeartbeat_t h; ids(h.readerId, h.writerId); h.lastSN.low = 3;
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createMessageHeartbeat(&m, prefix(), &h));
    CHECK(m.w_pos == 52 && m.length == 52);
    CHECK(m.buffer[20] == HEARTBEAT && be16(m, 22) == 28);
    U9281_DONE();
}

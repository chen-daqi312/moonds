#include "u9281ff1ed4_submsg.hpp"
#include <algorithm>
using namespace u9281;
int main() {
    // Fixed 28-octet body; flags BIT0 endianness, BIT1 final, BIT2 liveliness, nothing above bit 2.
    SubmsgHeartbeat_t h; ids(h.readerId, h.writerId); h.firstSN.low = 1; h.lastSN.low = 9; h.count = 2;
    h.finalFlag = true; h.livelinessFlag = true; h.SubmessageHeader.flags[5] = true;
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createSubmessageHeartbeat(&m, &h));
    CHECK(m.w_pos == 4 + 28 && be16(m, 2) == 28);
    CHECK(m.buffer[0] == HEARTBEAT && m.buffer[1] == (BIT(0) | BIT(1) | BIT(2)));
    CHECK(m.buffer[4 + 15] == 1 && m.buffer[4 + 23] == 9 && m.buffer[4 + 27] == 2);
    SubmsgHeartbeat_t k = h; k.endiannessFlag = false; k.finalFlag = false; k.livelinessFlag = false;
    CDRMessage_t n; CDRMessageCreator::createSubmessageHeartbeat(&n, &k);
    CHECK(n.buffer[1] == 0);
    CHECK(std::equal(m.buffer.begin() + 4, m.buffer.end(), n.buffer.begin() + 4));
    U9281_DONE();
}

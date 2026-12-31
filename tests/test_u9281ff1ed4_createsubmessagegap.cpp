#include "u9281ff1ed4_submsg.hpp"
#include <algorithm>
using namespace u9281;
int main() {
    // Body readerId ++ writerId ++ gapStart (8) ++ gapList = 24 + tail; only BIT(0) can be set.
    SubmsgGap_t g; ids(g.readerId, g.writerId); g.gapStart.low = 4; g.gapList = snset(1);
    g.SubmessageHeader.flags[3] = true;
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createSubmessageGap(&m, &g));
    const uint16_t tail = 4 + 4;
    CHECK(m.w_pos == 4 + 24 + tail && be16(m, 2) == 24 + tail);
    CHECK(m.buffer[0] == GAP && m.buffer[1] == BIT(0));
    CHECK(m.buffer[4 + 8 + 7] == 4);                 // gapStart low word, big-endian
    SubmsgGap_t h = g; h.endiannessFlag = false;
    CDRMessage_t n; CDRMessageCreator::createSubmessageGap(&n, &h);
    CHECK(n.buffer[1] == 0);
    CHECK(std::equal(m.buffer.begin() + 4, m.buffer.end(), n.buffer.begin() + 4));
    U9281_DONE();
}

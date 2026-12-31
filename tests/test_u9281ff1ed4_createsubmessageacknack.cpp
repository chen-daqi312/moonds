#include "u9281ff1ed4_submsg.hpp"
#include <algorithm>
using namespace u9281;
int main() {
    // Body readerId ++ writerId ++ readerSNState ++ count = 20 + tail; flags reset then BIT0/BIT1 only;
    // the header keeps the caller's id and carries the body length.
    SubmsgAcknack_t a; ids(a.readerId, a.writerId); a.readerSNState = snset(2); a.count = 5;
    a.SubmessageHeader.flags[6] = true;              // stale caller flag: ignored
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createSubmessageAcknack(&m, &a));
    const uint16_t tail = 4 + 4 * 2;                 // numBits + two bitmap words
    CHECK(m.w_pos == 4 + 20 + tail);
    CHECK(m.buffer[0] == ACKNACK && m.buffer[1] == BIT(0));
    CHECK(be16(m, 2) == 20 + tail && a.SubmessageHeader.submessageLength == 20 + tail);
    CHECK(m.buffer[4 + 3] == 0xC7 && m.buffer[8 + 3] == 0xC2);
    CHECK(m.buffer[m.w_pos - 1] == 5);               // count, big-endian
    // body octets do not depend on endiannessFlag; finalFlag sets BIT(1)
    SubmsgAcknack_t b = a; b.endiannessFlag = false; b.finalFlag = true;
    CDRMessage_t n;
    CDRMessageCreator::createSubmessageAcknack(&n, &b);
    CHECK(n.buffer[1] == BIT(1));
    CHECK(std::equal(m.buffer.begin() + 4, m.buffer.end(), n.buffer.begin() + 4));
    // the caller's submessageId is not overwritten
    SubmsgAcknack_t c = a; c.SubmessageHeader.submessageId = 0x33;
    CDRMessage_t o; CDRMessageCreator::createSubmessageAcknack(&o, &c);
    CHECK(o.buffer[0] == 0x33);
    U9281_DONE();
}

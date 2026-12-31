#include "u9281ff1ed4_submsg.hpp"
using namespace u9281;
int main() {
    // header ++ submessage header ++ body = 48 + tail octets.
    SubmsgGap_t g; ids(g.readerId, g.writerId); g.gapStart.low = 1; g.gapList = snset(0);
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createMessageGap(&m, prefix(), &g));
    CHECK(m.w_pos == 48 + 4 && m.length == m.w_pos);
    CHECK(m.buffer[20] == GAP && be16(m, 22) == 24 + 4);
    U9281_DONE();
}

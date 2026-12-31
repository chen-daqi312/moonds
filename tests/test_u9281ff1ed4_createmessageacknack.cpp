#include "u9281ff1ed4_submsg.hpp"
using namespace u9281;
int main() {
    // With room for everything: RTPS header ++ submessage header ++ body = 44 + tail octets.
    SubmsgAcknack_t a; ids(a.readerId, a.writerId); a.readerSNState = snset(1); a.count = 3;
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createMessageAcknack(&m, prefix(), &a));
    CHECK(m.w_pos == 44 + 4 + 4 && m.length == m.w_pos);
    CHECK(m.buffer[0] == 'R' && m.buffer[3] == 'S' && m.buffer[8] == 1 && m.buffer[19] == 12);
    CHECK(m.buffer[20] == ACKNACK && be16(m, 22) == 20 + 8);
    U9281_DONE();
}

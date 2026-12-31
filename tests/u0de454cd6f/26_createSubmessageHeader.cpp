#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessage_t m; m.msg_endian = BIGEND; SubmessageHeader_t s; s.submessageId = DATA; s.flags[0] = s.flags[2] = true;
    CHECK(CDRMessageCreator::createSubmessageHeader(&m, &s, 0x0102)); CHECK(m.w_pos == 4 && m.length == 4);
    CHECK(m.buffer[0] == 0x15 && m.buffer[1] == 0x05 && m.buffer[2] == 0x01 && m.buffer[3] == 0x02);
    CDRMessage_t l; l.msg_endian = LITTLEEND; CHECK(CDRMessageCreator::createSubmessageHeader(&l, &s, 0x0102));
    CHECK(l.buffer[2] == 0x02 && l.buffer[3] == 0x01);
    CDRMessage_t f(3); CHECK(!CDRMessageCreator::createSubmessageHeader(&f, &s, 1));
    DONE();
}

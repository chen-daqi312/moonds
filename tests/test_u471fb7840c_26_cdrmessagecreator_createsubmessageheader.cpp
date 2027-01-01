// u471fb7840c · definition 26/36: CDRMessageCreator::createSubmessageHeader (src/cpp/CDRMessageCreator.cpp)
#include "u471fb7840c_check.hpp"
#include <cstring>
using namespace u471f;
int main() {
    // id, flags, 16-bit length in the message's byte order: 4 bytes, then length = pos.
    SubmessageHeader_t sh; sh.submessageId = HEARTBEAT; sh.flags[0] = true; sh.flags[1] = true;
    CDRMessage_t big;
    CHECK(CDRMessageCreator::createSubmessageHeader(&big, &sh, 0x0102));
    CHECK(big.w_pos == 4 && big.length == 4);
    CHECK(big.buffer[0] == 0x07 && big.buffer[1] == 0x03 && big.buffer[2] == 0x01 && big.buffer[3] == 0x02);
    CDRMessage_t little; little.msg_endian = LITTLEEND;
    CHECK(CDRMessageCreator::createSubmessageHeader(&little, &sh, 0x0102));
    CHECK(little.buffer[2] == 0x02 && little.buffer[3] == 0x01);
    CDRMessage_t tiny(3);
    CHECK(!CDRMessageCreator::createSubmessageHeader(&tiny, &sh, 1));  // 4 octets do not fit
    U471F_DONE();
}

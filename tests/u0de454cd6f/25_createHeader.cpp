#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessage_t m; Header_t h; h.guidPrefix.value[0] = 0xAA; h.guidPrefix.value[11] = 0xBB;
    CHECK(CDRMessageCreator::createHeader(&m, &h)); CHECK(m.w_pos == 20 && m.length == 20 && m.max_size == 20);
    CHECK(m.buffer[0] == 'R' && m.buffer[1] == 'T' && m.buffer[2] == 'P' && m.buffer[3] == 'S');
    CHECK(m.buffer[4] == 2 && m.buffer[5] == 1 && m.buffer[8] == 0xAA && m.buffer[19] == 0xBB);
    CHECK(!CDRMessageCreator::addOctet(&m, 1));
    DONE();
}

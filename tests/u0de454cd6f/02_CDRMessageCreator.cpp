#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessage_t m; CDRMessageCreator::initCDRMsg(&m, 8); m.msg_endian = BIGEND;
    CHECK(CDRMessageCreator::addUshort(&m, 0x0102)); CHECK(m.buffer[0] == 1 && m.buffer[1] == 2);
    DONE();
}

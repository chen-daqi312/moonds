#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessage_t m; CHECK(CDRMessage::initCDRMsg(&m, 16));
    CHECK(m.max_size == 16 && m.w_pos == 0 && m.length == 0);
    CHECK(CDRMessageCreator::addOctet(&m, 0xAB)); CHECK(m.w_pos == 1);
    m.w_pos = 0; octet o = 0; CHECK(CDRMessage::readOctet(&m, &o)); CHECK(o == 0xAB);
    DONE();
}

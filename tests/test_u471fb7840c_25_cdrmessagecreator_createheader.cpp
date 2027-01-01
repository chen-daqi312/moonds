// u471fb7840c · definition 25/36: CDRMessageCreator::createHeader (src/cpp/CDRMessageCreator.cpp)
#include "u471fb7840c_check.hpp"
#include <cstring>
using namespace u471f;
int main() {
    // 'R','T','P','S', version, vendor, twelve prefix octets: 20 bytes, then length = pos.
    Header_t h; h.guidPrefix = prefix();
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createHeader(&m, &h));
    CHECK(m.w_pos == 20 && m.length == 20);
    CHECK(std::memcmp(m.buffer.data(), "RTPS", 4) == 0);
    CHECK(m.buffer[4] == 2 && m.buffer[5] == 1 && m.buffer[6] == 0 && m.buffer[7] == 0);
    for (int i = 0; i < 12; ++i) CHECK(m.buffer[8 + i] == i + 1);
    CDRMessage::addOctet(&m, 0);            // the 20-octet buffer is exactly full:
    CHECK(m.buffer.size() == 20 && m.w_pos == 20);  // the append is refused
    U471F_DONE();
}

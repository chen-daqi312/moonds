// u471fb7840c · definition 14/36: CDRMessage_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // A fresh message is empty, at position 0 and big-endian; a copy copies the bytes too.
    CDRMessage_t m;
    CHECK(m.w_pos == 0 && m.length == 0 && m.msg_endian == BIGEND && m.buffer.empty());
    CDRMessage::addOctet(&m, 0x11); CDRMessage::addOctet(&m, 0x22);
    CDRMessage_t c(m);
    CHECK(c.w_pos == 2 && c.max_size == m.max_size && c.msg_endian == m.msg_endian);
    CHECK(c.buffer.size() == 2 && c.buffer[0] == 0x11 && c.buffer[1] == 0x22);
    m.buffer[0] = 0x99;
    CHECK(c.buffer[0] == 0x11);  // independent storage
    U471F_DONE();
}

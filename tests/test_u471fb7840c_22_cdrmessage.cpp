// u471fb7840c · definition 22/36: CDRMessage (include/eprosimartps/CDRMessage.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // CDRMessage: add* appends at the end and fails without change past max_size; read* takes bytes
    // at the read position; addDataReversed is the byte-swapped variant.
    CDRMessage_t m;
    CHECK(CDRMessage::initCDRMsg(&m, 6));
    CHECK(CDRMessage::addUInt32(&m, 0x01020304u));
    CHECK(m.w_pos == 4);
    CHECK(!CDRMessage::addUInt32(&m, 0x05060708u));   // 8 > 6: refused
    CHECK(m.w_pos == 4 && m.buffer.size() == 4);      // nothing changed
    const octet two[2] = {0xAA, 0xBB};
    CHECK(CDRMessage::addDataReversed(&m, two, 2));
    CHECK(m.buffer[4] == 0xBB && m.buffer[5] == 0xAA);
    CHECK(CDRMessage::setPos(&m, 0));
    uint32_t v = 0;
    CHECK(CDRMessage::readUInt32(&m, &v) && v == 0x01020304u);
    octet back[2] = {0, 0};
    CHECK(CDRMessage::readDataReversed(&m, back, 2) && back[0] == 0xAA && back[1] == 0xBB);
    octet extra = 0;
    CHECK(!CDRMessage::readOctet(&m, &extra));        // fewer bytes remain than requested
    U471F_DONE();
}

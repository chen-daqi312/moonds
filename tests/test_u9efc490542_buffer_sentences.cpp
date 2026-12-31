// Unit u9efc490542 — CdrMessageBuffer sentences.
// One check block per sentence of the theory (include/eprosimartps/CDRMessage.h semantics).
#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
#include <vector>
using namespace moonds::rtps;
using M = CDRMessage;
using B = std::vector<octet>;

int main() {
    // initCDRMsg(msg, size): empties the buffer, sets w_pos = length = 0, max_size = size; msg_endian kept.
    { CDRMessage_t m; m.msg_endian = LITTLEEND; octet x = 7; M::addData(&m, &x, 1); m.length = 9;
      CHECK(M::initCDRMsg(&m, 100));
      CHECK(m.buffer.empty() && m.w_pos == 0 && m.length == 0 && m.max_size == 100);
      CHECK(m.msg_endian == LITTLEEND); }  // msg_endian is not touched

    // The one-argument form uses RTPS_MESSAGE_DEFAULT_SIZE (10000; current CdrMessage theory).
    { CDRMessage_t m; m.max_size = 1; M::initCDRMsg(&m); CHECK(m.max_size == RTPS_MESSAGE_DEFAULT_SIZE); }

    // addData succeeds iff pos + n <= max_size; on failure the message is unchanged.
    { CDRMessage_t m; M::initCDRMsg(&m, 4); octet d[4] = {1, 2, 3, 4};
      CHECK(M::addData(&m, d, 3)); CHECK(m.w_pos == 3 && (m.buffer == B{1, 2, 3}));
      CHECK(!M::addData(&m, d, 2)); CHECK(m.w_pos == 3 && m.buffer.size() == 3);
      CHECK(M::addData(&m, d, 1)); CHECK(m.w_pos == 4 && m.buffer.back() == 1); }

    // addOctet ignores addData's result and always reports true (overflow silently dropped).
    { CDRMessage_t m; M::initCDRMsg(&m, 0);
      CHECK(M::addOctet(&m, 5)); CHECK(m.w_pos == 0 && m.buffer.empty()); }

    // addUInt16 always reports true; both paths produce the msg_endian encoding.
    { CDRMessage_t m; M::initCDRMsg(&m, 8); m.msg_endian = BIGEND;
      CHECK(M::addUInt16(&m, 0x1234)); m.msg_endian = LITTLEEND;
      CHECK(M::addUInt16(&m, 0x1234));
      CHECK((m.buffer == B{0x12, 0x34, 0x34, 0x12})); }

    // On the swapped path a near-full buffer (room for one byte) receives only the first byte.
    { CDRMessage_t m; M::initCDRMsg(&m, 1);
      m.msg_endian = (DEFAULT_ENDIAN == BIGEND) ? LITTLEEND : BIGEND;
      CHECK(M::addUInt16(&m, 0x1234)); CHECK(m.w_pos == 1); }

    // addDataReversed appends in reverse order; appendMsg(a,b) is addData(a, b's bytes).
    { CDRMessage_t a, b; M::initCDRMsg(&a, 10); M::initCDRMsg(&b, 10); octet d[3] = {1, 2, 3};
      CHECK(M::addDataReversed(&b, d, 3)); CHECK((b.buffer == B{3, 2, 1}));
      CHECK(M::appendMsg(&a, &b)); CHECK(a.buffer == b.buffer && a.w_pos == 3);
      CDRMessage_t small; M::initCDRMsg(&small, 2); CHECK(!M::appendMsg(&small, &b)); }

    // addEntityId: strict guard pos+4>=max_size (one stricter than addData); verbatim any endian.
    { EntityId_t id(1, 2, 3, 0xc2); CDRMessage_t m; M::initCDRMsg(&m, 4);
      CHECK(!M::addEntityId(&m, &id)); CHECK(m.w_pos == 0);
      CDRMessage_t b, l; M::initCDRMsg(&b, 5); M::initCDRMsg(&l, 5);
      b.msg_endian = BIGEND; l.msg_endian = LITTLEEND;
      CHECK(M::addEntityId(&b, &id) && M::addEntityId(&l, &id));
      CHECK(b.buffer == l.buffer && (b.buffer == B{1, 2, 3, 0xc2})); }

    // addSequenceNumber: high (int32) then low (uint32) = 8 bytes in msg_endian.
    { SequenceNumber_t sn; sn.high = -1; sn.low = 2; CDRMessage_t m; M::initCDRMsg(&m, 8);
      CHECK(M::addSequenceNumber(&m, &sn));
      CHECK((m.buffer == B{0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 2})); }  // BIGEND default

    // addSequenceNumberSet: 8-byte base, then numBits (uint32) and one uint32 per bitmap word.
    { SequenceNumberSet_t s; s.base.low = 5; s.numBits = 1; s.bitmap = {0x80000000u};
      CDRMessage_t m; M::initCDRMsg(&m, 64); CHECK(M::addSequenceNumberSet(&m, &s));
      CHECK(m.w_pos == 16 && m.buffer[7] == 5 && m.buffer[12] == 0x80); }

    // Readers fail iff fewer bytes remain after w_pos; decode in msg_endian and advance cursor.
    { CDRMessage_t m; M::initCDRMsg(&m, 32); m.msg_endian = LITTLEEND;
      M::addUInt32(&m, 0xA1B2C3D4); M::addUInt16(&m, 0x0102);
      SequenceNumber_t sn; sn.high = 3; sn.low = 4; M::addSequenceNumber(&m, &sn);
      M::addOctet(&m, 9); m.w_pos = 0;
      uint32_t u = 0; uint16_t s = 0; SequenceNumber_t r; octet o = 0;
      CHECK(M::readUInt32(&m, &u) && u == 0xA1B2C3D4 && m.w_pos == 4);
      CHECK(M::readUInt16(&m, &s) && s == 0x0102 && m.w_pos == 6);
      CHECK(M::readSequenceNumber(&m, &r) && r.high == 3 && r.low == 4 && m.w_pos == 14);
      CHECK(M::readOctet(&m, &o) && o == 9 && m.w_pos == 15);
      CHECK(!M::readOctet(&m, &o) && m.w_pos == 15);  // no more bytes: fail
      m.w_pos = 13; int32_t i = 0; CHECK(!M::readInt32(&m, &i) && m.w_pos == 13);
      m.w_pos = 0; octet d[3]; CHECK(M::readDataReversed(&m, d, 3) && d[0] == 0xB2 && d[2] == 0xD4);
      m.w_pos = 0; CHECK(M::readData(&m, d, 3) && d[0] == 0xD4); }

    DONE();
}

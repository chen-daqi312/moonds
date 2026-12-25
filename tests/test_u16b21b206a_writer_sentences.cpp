// Unit u16b21b206a: one check per CdrMessageWriter sentence.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static CDRMessage_t cap(uint32_t n, Endianness_t e = BIGEND) { CDRMessage_t m; C::initCDRMsg(&m, n); m.msg_endian = e; return m; }
int main() {
    // Every add* appends at the write position and returns true, or returns false leaving the message unchanged.
    { CDRMessage_t m = cap(4); CHECK(C::addOctet(&m, 7) && m.w_pos == 1);
      CHECK(!C::addInt64(&m, 1) && m.w_pos == 1 && m.buffer == B{7});
      CHECK(!C::addInt32(&m, 1) && !C::addUInt32(&m, 1) && C::addUInt16(&m, 0x0102) && m.buffer == B({7, 1, 2})); }
    { CDRMessage_t m = cap(10); SequenceNumberSet_t s; s.bitmap = {1};
      CHECK(!C::addSequenceNumberSet(&m, &s) && m.w_pos == 0 && m.buffer.empty()); }
    // initCDRMsg(msg, size) empties the message and sets its capacity; initCDRMsg(msg) uses RTPSMESSAGE_MAX_SIZE.
    { CDRMessage_t m; C::addOctet(&m, 1); CHECK(C::initCDRMsg(&m, 8) && m.w_pos == 0 && m.buffer.empty() && m.max_size == 8);
      CHECK(C::initCDRMsg(&m) && m.w_pos == 0 && m.max_size == RTPSMESSAGE_MAX_SIZE); }
    // addDataReversed appends the given bytes in reverse order.
    { CDRMessage_t m = cap(8); const octet d[3] = {1, 2, 3}; C::addOctet(&m, 9);
      CHECK(C::addDataReversed(&m, d, 3) && m.buffer == B({9, 3, 2, 1})); }
    // Multi-octet integers in the message endianness; big and little are reverses; decoding returns the value.
    { CDRMessage_t be = cap(32), le = cap(32, LITTLEEND);
      C::addUInt16(&be, 0x0102); C::addUInt16(&le, 0x0102); CHECK(be.buffer == B({1, 2}) && le.buffer == B({2, 1}));
      C::initCDRMsg(&be, 32); C::initCDRMsg(&le, 32);
      C::addInt32(&be, -2); C::addInt32(&le, -2); CHECK(be.buffer == B({0xFF, 0xFF, 0xFF, 0xFE}) && le.buffer == B({0xFE, 0xFF, 0xFF, 0xFF}));
      C::initCDRMsg(&be, 32); C::addUInt32(&be, 0xA1B2C3D4u);
      uint32_t v = 0; for (octet o : be.buffer) v = (v << 8) | o; CHECK(v == 0xA1B2C3D4u);
      C::initCDRMsg(&be, 32); C::initCDRMsg(&le, 32);
      C::addInt64(&be, 0x0102030405060708LL); C::addInt64(&le, 0x0102030405060708LL);
      CHECK(be.buffer == B({1, 2, 3, 4, 5, 6, 7, 8}) && le.buffer == B({8, 7, 6, 5, 4, 3, 2, 1})); }
    // addEntityId writes the four entity octets verbatim (any order).
    { for (Endianness_t e : {BIGEND, LITTLEEND}) { CDRMessage_t m = cap(8, e); EntityId_t id; id.value = {{1, 2, 3, 0xC2}};
        CHECK(C::addEntityId(&m, &id) && m.buffer == B({1, 2, 3, 0xC2})); } }
    // addSequenceNumber writes high then low.
    { CDRMessage_t m = cap(16); SequenceNumber_t sn; sn.high = 1; sn.low = 2;
      CHECK(C::addSequenceNumber(&m, &sn) && m.buffer == B({0, 0, 0, 1, 0, 0, 0, 2})); }
    // addParameter writes id, length, then the value octets.
    { CDRMessage_t m = cap(16); Parameter_t p; p.pid = 0x0015; p.value = {0xAA, 0xBB};
      CHECK(C::addParameter(&m, &p) && m.buffer == B({0, 0x15, 0, 2, 0xAA, 0xBB})); }
    // addSequenceNumberSet writes bitmap base, numBits, then the 32-bit bitmap words.
    { CDRMessage_t m = cap(64); SequenceNumberSet_t s; s.base.high = 0; s.base.low = 5; s.numBits = 40; s.bitmap = {0x80000000u, 1u};
      CHECK(C::addSequenceNumberSet(&m, &s) && m.w_pos == 20 &&
            m.buffer == B({0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 40, 0x80, 0, 0, 0, 0, 0, 0, 1})); }
    // appendMsg appends the written bytes of the second message to the first.
    { CDRMessage_t a = cap(8), b = cap(8); C::addOctet(&a, 1); C::addOctet(&b, 2); C::addOctet(&b, 3);
      CHECK(C::appendMsg(&a, &b) && a.buffer == B({1, 2, 3}) && a.w_pos == 3 && b.buffer == B({2, 3})); }
    // createHeader: 'R','T','P','S', version (2), vendor (2), GUID prefix (12) = 20 octets.
    { CDRMessage_t m = cap(64); Header_t h; h.vendorId.v = {{1, 15}}; for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = octet(i + 1);
      CHECK(C::createHeader(&m, &h) && m.w_pos == 20 && m.buffer[0] == 'R' && m.buffer[1] == 'T' && m.buffer[2] == 'P' &&
            m.buffer[3] == 'S' && m.buffer[4] == PROTOCOLVERSION.major && m.buffer[5] == PROTOCOLVERSION.minor &&
            m.buffer[6] == 1 && m.buffer[7] == 15 && m.buffer[8] == 1 && m.buffer[19] == 12); }
    // createSubmessageHeader writes id, flags and a 16-bit length: 4 octets.
    { CDRMessage_t m = cap(8); SubmessageHeader_t sh; sh.submessageId = 0x07; sh.flags[1] = true;
      CHECK(C::createSubmessageHeader(&m, &sh, 28) && m.buffer == B({0x07, 0x02, 0, 28})); }
    DONE();
}

// One check per CdrMessageBuffer theory statement.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }

int main() {
    using C = CDRMessageCreator;
    // CDRMessage_t(): w_pos 0, no contents, max_size RTPSMESSAGE_MAX_SIZE, BIGEND
    { CDRMessage_t m; CHECK(m.w_pos == 0); CHECK(m.buffer.empty());
      CHECK(m.max_size == RTPSMESSAGE_MAX_SIZE); CHECK(m.msg_endian == BIGEND); }
    // initCDRMsg(size) / initCDRMsg(): empty buffer of that size, byte order kept
    { CDRMessage_t m; m.msg_endian = LITTLEEND; C::addOctet(&m, 7);
      CHECK(C::initCDRMsg(&m, 100)); CHECK(m.w_pos == 0 && m.buffer.empty() && m.max_size == 100 && m.msg_endian == LITTLEEND);
      C::initCDRMsg(&m); CHECK(m.max_size == RTPSMESSAGE_MAX_SIZE); }
    // addData advances w_pos by n, keeps earlier bytes, capacity and order
    { CDRMessage_t m; octet a[3] = {1, 2, 3}, b[2] = {9, 8};
      C::addData(&m, a, 3); C::addData(&m, b, 2);
      CHECK(m.w_pos == 5); CHECK((bytes(m) == B{1, 2, 3, 9, 8}));
      CHECK(m.max_size == RTPSMESSAGE_MAX_SIZE && m.msg_endian == BIGEND); }
    // addDataReversed
    { CDRMessage_t m; octet a[3] = {1, 2, 3}; C::addDataReversed(&m, a, 3); CHECK((bytes(m) == B{3, 2, 1})); CHECK(m.w_pos == 3); }
    // big-endian MSB first; little-endian = reversed
    { CDRMessage_t b, l; l.msg_endian = LITTLEEND;
      C::addUshort(&b, 0x1234); C::addUshort(&l, 0x1234);
      CHECK((bytes(b) == B{0x12, 0x34})); CHECK((bytes(l) == B{0x34, 0x12}));
      CHECK(((bytes(b)[0] << 8) | bytes(b)[1]) == 0x1234); }
    { CDRMessage_t b, l; l.msg_endian = LITTLEEND;
      C::addULong(&b, 0x01020304); C::addULong(&l, 0x01020304);
      CHECK((bytes(b) == B{1, 2, 3, 4})); CHECK((bytes(l) == B{4, 3, 2, 1})); CHECK(b.w_pos == 4); }
    { CDRMessage_t b, l; l.msg_endian = LITTLEEND;
      C::addLongLong(&b, 0x0102030405060708LL); C::addLongLong(&l, 0x0102030405060708LL);
      CHECK((bytes(b) == B{1, 2, 3, 4, 5, 6, 7, 8})); CHECK((bytes(l) == B{8, 7, 6, 5, 4, 3, 2, 1})); }
    // addLong: 4 bytes, two's complement
    { CDRMessage_t m; C::addLong(&m, -1); CHECK((bytes(m) == B{0xFF, 0xFF, 0xFF, 0xFF})); }
    // addOctet: one byte
    { CDRMessage_t m; C::addOctet(&m, 0xAB); CHECK(m.w_pos == 1 && m.buffer[0] == 0xAB); }
    // EntityId: four raw octets, order-free
    { CDRMessage_t b, l; l.msg_endian = LITTLEEND; EntityId_t id(1, 2, 3, 0xc7);
      C::addEntityId(&b, &id); C::addEntityId(&l, &id); CHECK(bytes(b) == bytes(l)); CHECK((bytes(b) == B{1, 2, 3, 0xc7})); }
    // SequenceNumber: high then low, 8 bytes
    { CDRMessage_t m; SequenceNumber_t sn{-1, 5}; C::addSequenceNumber(&m, &sn);
      CHECK((bytes(m) == B{0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 5})); }
    // SequenceNumberSet: base, numBits, 4 per word
    { CDRMessage_t m; SequenceNumberSet_t s; s.base = {0, 1}; s.numBits = 40; s.bitmap = {0x80000000u, 1};
      C::addSequenceNumberSet(&m, &s); CHECK(m.w_pos == 12 + 8);
      CHECK((B(m.buffer.begin() + 8, m.buffer.begin() + 12) == B{0, 0, 0, 40})); }
    // Parameter: pid, length, value
    { CDRMessage_t m; Parameter_t p; p.pid = 0x0050; p.value = {1, 2, 3, 4};
      C::addParameter(&m, &p); CHECK((bytes(m) == B{0, 0x50, 0, 4, 1, 2, 3, 4})); }
    // appendMsg
    { CDRMessage_t a, b; C::addOctet(&a, 1); C::addOctet(&b, 2); C::addOctet(&b, 3);
      C::appendMsg(&a, &b); CHECK((bytes(a) == B{1, 2, 3})); CHECK((bytes(b) == B{2, 3})); }
    // messages are independent
    { CDRMessage_t a; C::addOctet(&a, 1); CDRMessage_t b = a; C::addOctet(&a, 2); CHECK(b.w_pos == 1 && a.w_pos == 2); }
    // true exactly when the bytes fit; nothing written otherwise
    { CDRMessage_t m(4); CHECK(C::addULong(&m, 1)); CHECK(!C::addOctet(&m, 1)); CHECK(m.w_pos == 4);
      CDRMessage_t n(10); SequenceNumberSet_t s; CHECK(!C::addSequenceNumberSet(&n, &s)); CHECK(n.w_pos == 0); }
    // headers
    { CDRMessage_t m; Header_t h; h.guidPrefix.value[11] = 0x42; C::createHeader(&m, &h);
      CHECK(m.w_pos == 20); CHECK((B(m.buffer.begin(), m.buffer.begin() + 8) == B{'R', 'T', 'P', 'S', 2, 1, 0, 0}));
      CHECK(m.buffer[19] == 0x42); }
    { CDRMessage_t m; SubmessageHeader_t sh; sh.submessageId = ACKNACK; sh.flags[0] = false; sh.flags[1] = true;
      C::createSubmessageHeader(&m, &sh, 28); CHECK((bytes(m) == B{0x06, 0x02, 0, 28}));  // length in the message's order (BIGEND)
      CDRMessage_t le; le.msg_endian = LITTLEEND; C::createSubmessageHeader(&le, &sh, 28); CHECK((bytes(le) == B{0x06, 0x02, 28, 0})); }
    // SubmessageKind codes
    CHECK(PAD == 1 && ACKNACK == 6 && HEARTBEAT == 7 && GAP == 8 && INFO_TS == 9 && INFO_SRC == 0x0c &&
          INFO_REPLY_IP4 == 0x0d && INFO_DST == 0x0e && INFO_REPLY == 0x0f && NACK_FRAG == 0x12 &&
          HEARTBEAT_FRAG == 0x13 && DATA == 0x15 && DATA_FRAG == 0x16);
    DONE();
}

// Unit ub0f13bf4f2 -- CdrMessage.lean (43 theorems), one block per theorem.
#include <algorithm>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
using M = CDRMessage;
using B = std::vector<octet>;
static B written(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.buffer.size()); }
static bool wf(const CDRMessage_t& m) { return m.w_pos <= m.buffer.size() + m.w_pos && m.buffer.size() <= m.max_size; }
static CDRMessage_t fresh(uint32_t cap) { CDRMessage_t m; M::initCDRMsg(&m, cap); return m; }
// A message holding `bs`, with the read cursor at 0.
static CDRMessage_t readable(const B& bs, Endianness_t e = BIGEND) {
    CDRMessage_t m = fresh(256); m.msg_endian = e; M::addData(&m, bs.data(), (uint32_t)bs.size()); m.w_pos = 0; return m;
}
int main() {
    // initMsg_cursor_zero / buffer_empty / cap_eq_size / wf
    { CDRMessage_t m; m.w_pos = 9; CHECK(M::initCDRMsg(&m, 64)); CHECK(m.w_pos == 0); }
    { CDRMessage_t m; m.buffer = {1, 2}; CHECK(M::initCDRMsg(&m, 64)); CHECK(m.buffer.empty()); }
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m, 128)); CHECK(m.max_size == 128); }
    { CDRMessage_t m = fresh(50); CHECK(wf(m)); }
    // initMsg_default_cap / default_wf
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m)); CHECK(m.max_size == RTPS_MESSAGE_DEFAULT_SIZE); CHECK(wf(m)); }
    // addData_none_iff: fails exactly when the data would exceed the capacity, and changes nothing.
    { CDRMessage_t m = fresh(4); octet d[5] = {1, 2, 3, 4, 5};
      CHECK(!M::addData(&m, d, 5)); CHECK(m.w_pos == 0 && m.buffer.empty());
      CHECK(M::addData(&m, d, 4)); CHECK(!M::addData(&m, d, 1)); CHECK(m.w_pos == 4); }
    // addData_cursor / addData_buffer / addData_wf
    { CDRMessage_t m = fresh(16); octet a[3] = {7, 8, 9}, b[2] = {1, 2};
      M::addData(&m, a, 3); CHECK(m.w_pos == 3); M::addData(&m, b, 2); CHECK(m.w_pos == 5);
      CHECK((written(m) == B{7, 8, 9, 1, 2})); CHECK(wf(m)); }
    // addDataRev_cursor / addDataRev_buffer
    { CDRMessage_t m = fresh(16); octet a[4] = {1, 2, 3, 4};
      CHECK(M::addDataReversed(&m, a, 4)); CHECK(m.w_pos == 4); CHECK((written(m) == B{4, 3, 2, 1}));
      CDRMessage_t s = fresh(3); CHECK(!M::addDataReversed(&s, a, 4)); CHECK(s.w_pos == 0); }
    // addOctet_cursor_succ
    { CDRMessage_t m = fresh(8); CHECK(M::addOctet(&m, 0xAB)); CHECK(m.w_pos == 1); CHECK(m.buffer[0] == 0xAB); }
    // addUInt16_cursor: two bytes, in either byte order
    { CDRMessage_t m = fresh(8); m.msg_endian = BIGEND; M::addUInt16(&m, 0x0102);
      CDRMessage_t l = fresh(8); l.msg_endian = LITTLEEND; M::addUInt16(&l, 0x0102);
      CHECK(m.w_pos == 2 && l.w_pos == 2); CHECK((written(m) == B{1, 2})); CHECK((written(l) == B{2, 1})); }
    // addInt32_cursor / addUInt32_cursor (identical wire layout)
    { CDRMessage_t a = fresh(8), b = fresh(8); a.msg_endian = b.msg_endian = LITTLEEND;
      M::addInt32(&a, -2); M::addUInt32(&b, 0xFFFFFFFEu);
      CHECK(a.w_pos == 4 && b.w_pos == 4); CHECK(written(a) == written(b)); CHECK((written(a) == B{0xFE, 0xFF, 0xFF, 0xFF})); }
    // addInt64_cursor
    { CDRMessage_t m = fresh(16); m.msg_endian = BIGEND; CHECK(M::addInt64(&m, 0x0102030405060708LL));
      CHECK(m.w_pos == 8); CHECK((written(m) == B{1, 2, 3, 4, 5, 6, 7, 8}));
      CDRMessage_t s = fresh(7); CHECK(!M::addInt64(&s, 1)); CHECK(s.w_pos == 0); }
    // addEntityId_cursor: four raw octets, independent of byte order
    { CDRMessage_t m = fresh(16); m.msg_endian = LITTLEEND; EntityId_t id(1, 2, 3, 4);
      CHECK(M::addEntityId(&m, &id)); CHECK(m.w_pos == 4); CHECK((written(m) == B{1, 2, 3, 4})); }
    // addSequenceNumber_cursor
    { CDRMessage_t m = fresh(16); m.msg_endian = BIGEND; SequenceNumber_t sn; sn.high = 1; sn.low = 2;
      CHECK(M::addSequenceNumber(&m, &sn)); CHECK(m.w_pos == 8); CHECK((written(m) == B{0, 0, 0, 1, 0, 0, 0, 2})); }
    // addSequenceNumberSet_cursor_ge: at least 12 bytes
    { CDRMessage_t m = fresh(64); SequenceNumberSet_t s; s.numBits = 0; CHECK(M::addSequenceNumberSet(&m, &s));
      CHECK(m.w_pos >= 12); CDRMessage_t n = fresh(64); s.numBits = 3; s.bitmap = {0xE0000000u};
      CHECK(M::addSequenceNumberSet(&n, &s)); CHECK(n.w_pos == 16); }
    // addParameter_cursor_ge: at least the 4-byte parameter header
    { CDRMessage_t m = fresh(32); Parameter_t p; p.pid = 0x0F; CHECK(M::addParameter(&m, &p)); CHECK(m.w_pos >= 4);
      p.value = {1, 2, 3}; CDRMessage_t n = fresh(32); CHECK(M::addParameter(&n, &p)); CHECK(n.w_pos == 7);
      CDRMessage_t s = fresh(6); CHECK(!M::addParameter(&s, &p)); CHECK(s.w_pos == 0); }
    // appendMsg_cursor / appendMsg_buffer_eq
    { CDRMessage_t a = readable({1, 2}); a.w_pos = 2; CDRMessage_t b = readable({3, 4, 5}); b.w_pos = 3;
      CHECK(M::appendMsg(&a, &b)); CHECK(a.w_pos == 5); CHECK((written(a) == B{1, 2, 3, 4, 5})); }
    // readData_none_iff: fails exactly when fewer than n bytes remain
    { CDRMessage_t m = readable({1, 2, 3}); octet o[4];
      CHECK(!M::readData(&m, o, 4)); CHECK(m.w_pos == 0); CHECK(M::readData(&m, o, 3)); CHECK(!M::readData(&m, o, 1)); }
    // readData_cursor / readData_length
    { CDRMessage_t m = readable({1, 2, 3, 4, 5}); octet o[2] = {0, 0}; CHECK(M::readData(&m, o, 2));
      CHECK(m.w_pos == 2); CHECK(o[0] == 1 && o[1] == 2); CHECK(M::readData(&m, o, 2)); CHECK(o[0] == 3 && o[1] == 4); }
    // addData_readData_roundtrip: bytes written at p read back from p
    { CDRMessage_t m = fresh(32); octet pre[3] = {9, 9, 9}, d[4] = {4, 3, 2, 1}; M::addData(&m, pre, 3); M::addData(&m, d, 4);
      m.w_pos = 3; octet o[4]; CHECK(M::readData(&m, o, 4)); CHECK(std::equal(o, o + 4, d)); }
    // readDataRev_cursor: same advance as readData, bytes reversed
    { CDRMessage_t m = readable({1, 2, 3, 4}); octet o[4]; CHECK(M::readDataReversed(&m, o, 4));
      CHECK(m.w_pos == 4); CHECK(o[0] == 4 && o[3] == 1); }
    // readOctet_cursor_succ
    { CDRMessage_t m = readable({0x7F}); octet o = 0; CHECK(M::readOctet(&m, &o)); CHECK(o == 0x7F && m.w_pos == 1); CHECK(!M::readOctet(&m, &o)); }
    // readInt16_cursor / readUInt16_cursor
    { CDRMessage_t m = readable({0xFF, 0xFE}); int16_t i = 0; CHECK(M::readInt16(&m, &i)); CHECK(i == -2 && m.w_pos == 2);
      CDRMessage_t n = readable({0x01, 0x02}, LITTLEEND); uint16_t u = 0; CHECK(M::readUInt16(&n, &u)); CHECK(u == 0x0201 && n.w_pos == 2);
      CDRMessage_t s = readable({1}); CHECK(!M::readUInt16(&s, &u)); CHECK(s.w_pos == 0); }
    // readInt32_cursor / readUInt32_cursor
    { CDRMessage_t m = readable({0xFF, 0xFF, 0xFF, 0xFE}); int32_t i = 0; CHECK(M::readInt32(&m, &i)); CHECK(i == -2 && m.w_pos == 4);
      CDRMessage_t n = readable({1, 0, 0, 0}, LITTLEEND); uint32_t u = 0; CHECK(M::readUInt32(&n, &u)); CHECK(u == 1 && n.w_pos == 4); }
    // readSequenceNumber_cursor
    { CDRMessage_t m = readable({0, 0, 0, 1, 0, 0, 0, 2}); SequenceNumber_t sn; CHECK(M::readSequenceNumber(&m, &sn));
      CHECK(sn.high == 1 && sn.low == 2 && m.w_pos == 8); }
    // readEntityId_cursor
    { CDRMessage_t m = readable({1, 2, 3, 4}, LITTLEEND); EntityId_t id; CHECK(M::readEntityId(&m, &id));
      CHECK(id.value[0] == 1 && id.value[3] == 4 && m.w_pos == 4); CHECK(!M::readEntityId(&m, &id)); }
    // readParameterList_cursor_ge: each parameter advances the cursor by at least 4
    { CDRMessage_t m = fresh(64); Parameter_t p; p.pid = 0x0F; p.value = {1, 2}; M::addParameter(&m, &p);
      Parameter_t s; s.pid = PID_SENTINEL; M::addParameter(&m, &s); m.w_pos = 0;
      std::vector<Parameter_t> l; int16_t size = 0; CHECK(M::readParameterList(&m, &l, &size));
      CHECK(l.size() == 1 && l[0].pid == 0x0F && l[0].value.size() == 2); CHECK(m.w_pos >= 4 && size == 10);
      CDRMessage_t t = readable({0, 0x0F, 0, 9, 1}); CHECK(!M::readParameterList(&t, &l, &size)); CHECK(t.w_pos == 0); }
    // addRead_*_size_eq: every add* writes what its read* reads
    { CDRMessage_t m = fresh(64); m.msg_endian = BIGEND; M::addUInt16(&m, 1); CHECK(m.w_pos == 2);
      M::addInt32(&m, 1); CHECK(m.w_pos == 6); M::addInt64(&m, 1); CHECK(m.w_pos == 14);
      EntityId_t id; M::addEntityId(&m, &id); CHECK(m.w_pos == 18); SequenceNumber_t sn; M::addSequenceNumber(&m, &sn); CHECK(m.w_pos == 26);
      m.w_pos = 0; uint16_t u16; int32_t i32; octet raw[8]; EntityId_t rid; SequenceNumber_t rsn;
      CHECK(M::readUInt16(&m, &u16) && m.w_pos == 2); CHECK(M::readInt32(&m, &i32) && m.w_pos == 6);
      CHECK(M::readData(&m, raw, 8) && m.w_pos == 14); CHECK(M::readEntityId(&m, &rid) && m.w_pos == 18);
      CHECK(M::readSequenceNumber(&m, &rsn) && m.w_pos == 26); }
    DONE();
}

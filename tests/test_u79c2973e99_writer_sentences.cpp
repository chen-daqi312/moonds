// Unit u79c2973e99: one check per CdrMessageWriter theorem (38 theorems).
// enc16/32/64 lengths, endian reversal, decode/encode roundtrips, addData*, initCDRMsg,
// addOctet, addUInt16, addInt32, addUInt32, addInt64, addEntityId, addSequenceNumber,
// addParameter, addSequenceNumberSet, appendMsg, createHeader, createSubmessageHeader.
#include <cstdint>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

// Helpers
static CDRMessage_t cap(uint32_t n, Endianness_t e = BIGEND) {
    CDRMessage_t m; C::initCDRMsg(&m, n); m.msg_endian = e; return m;
}
static B enc16(bool big, uint16_t n) {
    return big ? B{octet(n >> 8), octet(n & 0xFF)} : B{octet(n & 0xFF), octet(n >> 8)};
}
static B enc32(bool big, uint32_t n) {
    return big ? B{octet(n>>24), octet(n>>16), octet(n>>8), octet(n)}
               : B{octet(n), octet(n>>8), octet(n>>16), octet(n>>24)};
}

int main() {
    // ── enc16_length: a 16-bit value occupies 2 octets in either byte order ──────────────
    { CDRMessage_t be = cap(16), le = cap(16, LITTLEEND);
      CHECK(C::addUInt16(&be, 0x0102) && be.w_pos == 2);
      CHECK(C::addUInt16(&le, 0x0102) && le.w_pos == 2); }

    // ── enc32_length: a 32-bit value occupies 4 octets in either byte order ──────────────
    { CDRMessage_t be = cap(16), le = cap(16, LITTLEEND);
      CHECK(C::addUInt32(&be, 0xA1B2C3D4u) && be.w_pos == 4);
      CHECK(C::addUInt32(&le, 0xA1B2C3D4u) && le.w_pos == 4); }

    // ── enc64_length: a 64-bit value occupies 8 octets in either byte order ──────────────
    { CDRMessage_t be = cap(16), le = cap(16, LITTLEEND);
      CHECK(C::addInt64(&be, 0x0102030405060708LL) && be.w_pos == 8);
      CHECK(C::addInt64(&le, 0x0102030405060708LL) && le.w_pos == 8); }

    // ── enc16_little_rev: little-endian 16-bit is the reverse of big-endian ─────────────
    { CDRMessage_t be = cap(8), le = cap(8, LITTLEEND);
      C::addUInt16(&be, 0x0102); C::addUInt16(&le, 0x0102);
      B rev(be.buffer.rbegin(), be.buffer.rend());
      CHECK(le.buffer == rev); }

    // ── enc32_little_rev: little-endian 32-bit is the reverse of big-endian ─────────────
    { CDRMessage_t be = cap(16), le = cap(16, LITTLEEND);
      C::addUInt32(&be, 0x01020304u); C::addUInt32(&le, 0x01020304u);
      B rev(be.buffer.rbegin(), be.buffer.rend());
      CHECK(le.buffer == rev); }

    // ── enc64_little_rev: little-endian 64-bit is the reverse of big-endian ─────────────
    { CDRMessage_t be = cap(16), le = cap(16, LITTLEEND);
      C::addInt64(&be, 0x0102030405060708LL); C::addInt64(&le, 0x0102030405060708LL);
      B rev(be.buffer.rbegin(), be.buffer.rend());
      CHECK(le.buffer == rev); }

    // ── dec16_enc16: decoding inverts encoding (big and little) ──────────────────────────
    { CHECK(enc16(true,  0x0102) == B({1, 2}));
      CHECK(enc16(false, 0x0102) == B({2, 1}));
      { CDRMessage_t be = cap(8); C::addUInt16(&be, 0xABCD);
        uint16_t v = uint16_t(be.buffer[0]<<8 | be.buffer[1]); CHECK(v == 0xABCD); }
      { CDRMessage_t le = cap(8, LITTLEEND); C::addUInt16(&le, 0xABCD);
        uint16_t v = uint16_t(le.buffer[1]<<8 | le.buffer[0]); CHECK(v == 0xABCD); } }

    // ── dec32_enc32: decoding inverts encoding (big and little) ──────────────────────────
    { CHECK(enc32(true,  0x01020304u) == B({1, 2, 3, 4}));
      CHECK(enc32(false, 0x01020304u) == B({4, 3, 2, 1}));
      { CDRMessage_t be = cap(8); C::addUInt32(&be, 0xA1B2C3D4u);
        uint32_t v = 0; for (octet o : be.buffer) v = (v << 8) | o; CHECK(v == 0xA1B2C3D4u); }
      { CDRMessage_t le = cap(8, LITTLEEND); C::addUInt32(&le, 0xA1B2C3D4u);
        uint32_t v = 0; for (int i=3;i>=0;i--) v = (v<<8)|le.buffer[i]; CHECK(v == 0xA1B2C3D4u); } }

    // ── enc32_octets: every encoded octet is below 256 (tautological in C++ octet) ───────
    { CDRMessage_t be = cap(16); C::addUInt32(&be, 0xFFFFFFFFu);
      for (octet o : be.buffer) CHECK(o <= 255); }

    // ── toU32_of_nonneg: a non-negative int32 has the same pattern as the equal uint32 ───
    { CDRMessage_t a = cap(8), b = cap(8); C::addInt32(&a, 0x01020304); C::addUInt32(&b, 0x01020304u);
      CHECK(a.buffer == b.buffer); }

    // ── toU32_neg_one: -1 is written as 0xFFFFFFFF ────────────────────────────────────────
    { CDRMessage_t m = cap(8); C::addInt32(&m, -1);
      CHECK(m.buffer == B({0xFF, 0xFF, 0xFF, 0xFF})); }

    // ── addData_buf: a successful append places the bytes right after the existing ones ───
    { CDRMessage_t m = cap(8); C::addOctet(&m, 0xAA);
      const octet d[3] = {1, 2, 3}; C::addData(&m, d, 3);
      CHECK(m.buffer == B({0xAA, 1, 2, 3})); }

    // ── addData_pos: a successful append advances the position by the byte count ──────────
    { CDRMessage_t m = cap(16); const octet d[5] = {0,1,2,3,4};
      C::addData(&m, d, 5); CHECK(m.w_pos == 5); }

    // ── addData_keeps: append keeps capacity, endianness and length field ─────────────────
    { CDRMessage_t m = cap(16, LITTLEEND); m.length = 7;
      const octet d[2] = {1,2}; C::addData(&m, d, 2);
      CHECK(m.max_size == 16 && m.msg_endian == LITTLEEND && m.length == 7); }

    // ── addData_none_iff: append fails exactly when it would exceed the capacity ──────────
    { CDRMessage_t m = cap(4); const octet d[5] = {};
      CHECK(!C::addData(&m, d, 5) && m.w_pos == 0 && m.buffer.empty()); }

    // ── addData_some: an append that fits succeeds ────────────────────────────────────────
    { CDRMessage_t m = cap(4); const octet d[4] = {9,8,7,6};
      CHECK(C::addData(&m, d, 4) && m.buffer == B({9,8,7,6})); }

    // ── addData_within: written bytes never exceed capacity after a successful append ─────
    { CDRMessage_t m = cap(10); const octet d[10] = {};
      C::addData(&m, d, 10); CHECK(m.w_pos <= m.max_size); }

    // ── initMsg_pos: initialisation resets the position to 0 ─────────────────────────────
    { CDRMessage_t m; C::addOctet(&m, 1); C::addOctet(&m, 2);
      CHECK(C::initCDRMsg(&m, 8) && m.w_pos == 0 && m.buffer.empty()); }

    // ── initMsg_size: initialisation sets the capacity to the given size ──────────────────
    { CDRMessage_t m; CHECK(C::initCDRMsg(&m, 42) && m.max_size == 42); }

    // ── initMsgDefault_size: default initialisation uses RTPSMESSAGE_MAX_SIZE ──────────────
    { CDRMessage_t m; CHECK(C::initCDRMsg(&m) && m.max_size == RTPSMESSAGE_MAX_SIZE); }

    // ── addDataReversed_buf: reversed append writes the reversed bytes ────────────────────
    { CDRMessage_t m = cap(16); const octet d[4] = {1,2,3,4};
      C::addDataReversed(&m, d, 4); CHECK(m.buffer == B({4,3,2,1})); }

    // ── addDataReversed_pos: reversed append advances by the same count as a plain append ─
    { CDRMessage_t m = cap(16); const octet d[4] = {1,2,3,4};
      C::addDataReversed(&m, d, 4); CHECK(m.w_pos == 4); }

    // ── addOctet_spec: adding an octet advances by 1 and writes that octet last ───────────
    { CDRMessage_t m = cap(8); C::addOctet(&m, 0x42);
      CHECK(m.w_pos == 1 && m.buffer == B({0x42})); }

    // ── addUInt16_spec: addUInt16 advances by 2 and the value decodes back ────────────────
    { for (bool big : {true, false}) {
        CDRMessage_t m = cap(8, big ? BIGEND : LITTLEEND);
        C::addUInt16(&m, 0xBEEF);
        uint16_t v = big ? uint16_t(m.buffer[0]<<8|m.buffer[1]) : uint16_t(m.buffer[1]<<8|m.buffer[0]);
        CHECK(m.w_pos == 2 && v == 0xBEEF); } }

    // ── addUInt32_spec: addUInt32 advances by 4 and the value decodes back ────────────────
    { for (bool big : {true, false}) {
        CDRMessage_t m = cap(8, big ? BIGEND : LITTLEEND);
        C::addUInt32(&m, 0xDEADBEEFu);
        uint32_t v = big ? uint32_t(m.buffer[0])<<24|uint32_t(m.buffer[1])<<16|uint32_t(m.buffer[2])<<8|m.buffer[3]
                         : uint32_t(m.buffer[3])<<24|uint32_t(m.buffer[2])<<16|uint32_t(m.buffer[1])<<8|m.buffer[0];
        CHECK(m.w_pos == 4 && v == 0xDEADBEEFu); } }

    // ── addInt32_pos: addInt32 advances by 4 ─────────────────────────────────────────────
    { CDRMessage_t m = cap(8); C::addInt32(&m, -42); CHECK(m.w_pos == 4); }

    // ── addInt32_eq_addUInt32: addInt32 of a non-negative value writes the same bytes as addUInt32 ─
    { CDRMessage_t a = cap(8), b = cap(8);
      C::addInt32(&a, 0x0A0B0C0D); C::addUInt32(&b, 0x0A0B0C0Du);
      CHECK(a.buffer == b.buffer); }

    // ── addInt64_pos: addInt64 advances by 8 ─────────────────────────────────────────────
    { CDRMessage_t m = cap(16); C::addInt64(&m, 0x0102030405060708LL); CHECK(m.w_pos == 8); }

    // ── addEntityId_spec: entity id is copied verbatim, independent of endianness ─────────
    { for (Endianness_t e : {BIGEND, LITTLEEND}) {
        CDRMessage_t m = cap(8, e); EntityId_t id; id.value = {{0xAA, 0xBB, 0xCC, 0xDD}};
        CHECK(C::addEntityId(&m, &id) && m.w_pos == 4 && m.buffer == B({0xAA,0xBB,0xCC,0xDD})); } }

    // ── addSequenceNumber_spec: 8 octets, high word first ────────────────────────────────
    { CDRMessage_t m = cap(16); SequenceNumber_t sn; sn.high = 1; sn.low = 2;
      CHECK(C::addSequenceNumber(&m, &sn) && m.w_pos == 8 &&
            m.buffer == B({0,0,0,1, 0,0,0,2})); }

    // ── addParameter_pos: a parameter occupies 4 + value-length octets ───────────────────
    { CDRMessage_t m = cap(16); Parameter_t p; p.pid = 0x0015; p.value = {0xAA, 0xBB};
      CHECK(C::addParameter(&m, &p) && m.w_pos == 6 &&
            m.buffer == B({0,0x15, 0,2, 0xAA,0xBB})); }

    // ── snsetBytes_length: an SN-set occupies 12 octets plus 4 per bitmap word ───────────
    { CDRMessage_t m = cap(64); SequenceNumberSet_t s;
      s.base.high = 0; s.base.low = 5; s.numBits = 40; s.bitmap = {0x80000000u, 1u};
      CHECK(C::addSequenceNumberSet(&m, &s) && m.w_pos == 12 + 4*2); }

    // ── appendMsg_buf: appending a message concatenates the written bytes ─────────────────
    { CDRMessage_t a = cap(16), b = cap(8); C::addOctet(&a, 1); C::addOctet(&b, 2); C::addOctet(&b, 3);
      CHECK(C::appendMsg(&a, &b) && a.buffer == B({1,2,3}) && b.buffer == B({2,3})); }

    // ── appendMsg_pos: appending advances by the second message's position ───────────────
    { CDRMessage_t a = cap(16), b = cap(8); C::addOctet(&a, 1); C::addOctet(&b, 2); C::addOctet(&b, 3);
      uint16_t pos_before = a.w_pos, bpos = b.w_pos;
      C::appendMsg(&a, &b); CHECK(a.w_pos == pos_before + bpos); }

    // ── headerBytes_length: a header with a 12-octet GUID prefix is 20 octets ───────────
    { CDRMessage_t m = cap(64); Header_t h;
      CHECK(C::createHeader(&m, &h) && m.w_pos == 20); }

    // ── headerBytes_magic: a header starts with the RTPS magic ───────────────────────────
    { CDRMessage_t m = cap(64); Header_t h; C::createHeader(&m, &h);
      CHECK(m.buffer[0]=='R' && m.buffer[1]=='T' && m.buffer[2]=='P' && m.buffer[3]=='S'); }

    // ── headerBytes_guid: the GUID prefix occupies octets 8 onwards of the header ─────────
    { CDRMessage_t m = cap(64); Header_t h;
      for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = octet(0x10 + i);
      C::createHeader(&m, &h);
      CHECK(m.buffer[8] == 0x10 && m.buffer[19] == 0x1B); }

    // ── createSubmessageHeader_spec: id first, flags second, 16-bit length in msg order ───
    { for (Endianness_t e : {BIGEND, LITTLEEND}) for (bool f0 : {true, false}) {
        SubmessageHeader_t sh; sh.submessageId = GAP; sh.flags[0] = f0;
        CDRMessage_t m; m.msg_endian = e;
        CHECK(C::createSubmessageHeader(&m, &sh, 0x0102) && m.w_pos == 4 && m.buffer[0] == GAP &&
              m.buffer[1] == (f0 ? 1 : 0) &&
              m.buffer[2] == (e == BIGEND ? 1 : 2) && m.buffer[3] == (e == BIGEND ? 2 : 1)); } }

    DONE();
}


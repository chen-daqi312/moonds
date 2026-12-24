// Unit u19c0805d6a: one block per theory sentence of CdrMessageBuffer and AckNackSubmessageSerialization.
// Each block is tagged with the sentence it checks and the Lean theorem(s) that sentence names.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static SubmsgAcknack_t ack(bool oldFlag0, bool endianness, bool fin, size_t words) {
    SubmsgAcknack_t a;
    a.SubmessageHeader.flags[0] = oldFlag0;
    for (int i = 2; i < 8; ++i) a.SubmessageHeader.flags[i] = true;
    a.endiannessFlag = endianness; a.finalFlag = fin;
    a.readerId = EntityId_t(0, 0, 1, 0x04); a.writerId = EntityId_t(0, 0, 1, 0x03);
    a.readerSNState.base = {0, 7}; a.readerSNState.numBits = 32 * static_cast<uint32_t>(words);
    for (size_t i = 0; i < words; ++i) a.readerSNState.bitmap.push_back(0x01020304u + static_cast<uint32_t>(i));
    a.count = 0x0A0B0C0D;
    return a;
}

int main() {
    // [CdrMessageBuffer] CDRMessage_t(): w_pos starts at 0.  → init_wPos
    { CDRMessage_t m; CHECK(m.w_pos == 0); }
    // [CdrMessageBuffer] CDRMessage_t(): there is no buffer yet.  → init_buf
    { CDRMessage_t m; CHECK(m.buffer.empty()); }
    // [CdrMessageBuffer] CDRMessage_t(): max_size is RTPSMESSAGE_MAX_SIZE.  → init_maxSize
    { CDRMessage_t m; CHECK(m.max_size == RTPSMESSAGE_MAX_SIZE); }
    // [CdrMessageBuffer] CDRMessage_t(): the byte order is BIGEND.  → init_endian
    { CDRMessage_t m; CHECK(m.msg_endian == BIGEND); }
    // [CdrMessageBuffer] ~CDRMessage_t(): each message owns its bytes, so releasing or changing one never changes another.  → messages_independent
    { CDRMessage_t a; C::addOctet(&a, 1); CDRMessage_t b = a; C::addOctet(&a, 2);
      { CDRMessage_t c = b; C::addOctet(&c, 9); }  // c released
      CHECK((bytes(b) == B{1})); CHECK((bytes(a) == B{1, 2})); }
    // [CdrMessageBuffer] createHeader / createSubmessageHeader: write the header at w_pos (used by the submessage modules).  → addData_prefix
    { CDRMessage_t m; C::addOctet(&m, 0xEE); Header_t h; C::createHeader(&m, &h);
      CHECK(m.w_pos == 21 && m.buffer[0] == 0xEE && m.buffer[1] == 'R');
      SubmessageHeader_t sh; sh.submessageId = GAP; C::createSubmessageHeader(&m, &sh, 4);
      CHECK(m.w_pos == 25 && m.buffer[21] == GAP && m.buffer[0] == 0xEE); }
    // [CdrMessageBuffer] initCDRMsg(msg,size) / initCDRMsg(msg): empty buffer of the given or default size.  → initWithSize_spec
    { CDRMessage_t m; C::addULong(&m, 5); CHECK(C::initCDRMsg(&m, 64)); CHECK(m.w_pos == 0 && m.buffer.empty() && m.max_size == 64);
      CHECK(C::initCDRMsg(&m)); CHECK(m.w_pos == 0 && m.max_size == RTPSMESSAGE_MAX_SIZE); }
    // [CdrMessageBuffer] appendMsg: appends the second message's bytes.  → appendMsg_spec
    { CDRMessage_t a, b; C::addOctet(&a, 1); C::addUshort(&b, 0x0203); CHECK(C::appendMsg(&a, &b));
      CHECK((bytes(a) == B{1, 2, 3})); CHECK(a.w_pos == 3); CHECK((bytes(b) == B{2, 3})); }
    // [CdrMessageBuffer] addData: appends n bytes.  → addData_wPos
    { CDRMessage_t m; octet d[4] = {4, 5, 6, 7}; C::addOctet(&m, 3); CHECK(C::addData(&m, d, 4));
      CHECK(m.w_pos == 5); CHECK((bytes(m) == B{3, 4, 5, 6, 7})); CHECK(m.msg_endian == BIGEND && m.max_size == RTPSMESSAGE_MAX_SIZE); }
    // [CdrMessageBuffer] addDataReversed: appends n bytes in reverse order.  → addDataReversed_spec
    { CDRMessage_t m; octet d[4] = {4, 5, 6, 7}; CHECK(C::addDataReversed(&m, d, 4)); CHECK((bytes(m) == B{7, 6, 5, 4})); CHECK(m.w_pos == 4); }
    // [CdrMessageBuffer] addOctet: one byte.  → addOctet_wPos
    { CDRMessage_t m; CHECK(C::addOctet(&m, 0x7F)); CHECK(m.w_pos == 1 && m.buffer[0] == 0x7F); }
    // [CdrMessageBuffer] addUshort: two bytes in the message's order.  → addUshort_wPos, addUshort_endian
    { CDRMessage_t b, l; l.msg_endian = LITTLEEND; C::addUshort(&b, 0xBEEF); C::addUshort(&l, 0xBEEF);
      CHECK(b.w_pos == 2 && l.w_pos == 2); CHECK((bytes(b) == B{0xBE, 0xEF})); CHECK((bytes(l) == B{0xEF, 0xBE})); }
    // [CdrMessageBuffer] addLong: four bytes, signed.  → addLong_wPos, s32_minus_one
    { CDRMessage_t m; C::addLong(&m, -1); CHECK(m.w_pos == 4); CHECK((bytes(m) == B{0xFF, 0xFF, 0xFF, 0xFF}));
      CDRMessage_t n; C::addLong(&n, -2); CHECK((bytes(n) == B{0xFF, 0xFF, 0xFF, 0xFE})); }
    // [CdrMessageBuffer] addULong: four bytes, unsigned.  → addULong_wPos
    { CDRMessage_t m; C::addULong(&m, 0xFFFFFFFEu); CHECK(m.w_pos == 4); CHECK((bytes(m) == B{0xFF, 0xFF, 0xFF, 0xFE})); }
    // [CdrMessageBuffer] addLongLong: eight bytes.  → addLongLong_wPos
    { CDRMessage_t m; C::addLongLong(&m, 0x1122334455667788LL); CHECK(m.w_pos == 8); CHECK((bytes(m) == B{0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88})); }
    // [CdrMessageBuffer] addEntityId: four raw octets.  → addEntityId_wPos, addEntityId_endian_free
    { CDRMessage_t b, l; l.msg_endian = LITTLEEND; EntityId_t id(0, 0, 2, 0xc2); C::addEntityId(&b, &id); C::addEntityId(&l, &id);
      CHECK(b.w_pos == 4); CHECK((bytes(b) == B{0, 0, 2, 0xc2})); CHECK(bytes(b) == bytes(l)); }
    // [CdrMessageBuffer] addParameter: pid, length, value.  → paramBytes_layout, addParameter_wPos
    { CDRMessage_t m; Parameter_t p; p.pid = 0x0015; p.value = {9, 8}; C::addParameter(&m, &p);
      CHECK(m.w_pos == 6); CHECK((bytes(m) == B{0x00, 0x15, 0x00, 0x02, 9, 8})); }
    // [CdrMessageBuffer] addSequenceNumber: high then low.  → snBytes_layout, addSequenceNumber_wPos
    { CDRMessage_t m; SequenceNumber_t sn{2, 0x10}; C::addSequenceNumber(&m, &sn); CHECK(m.w_pos == 8);
      CHECK((bytes(m) == B{0, 0, 0, 2, 0, 0, 0, 0x10})); }
    // [CdrMessageBuffer] addSequenceNumberSet: base, numBits, bitmap.  → snSetBytes_layout, addSequenceNumberSet_wPos
    { CDRMessage_t m; SequenceNumberSet_t s; s.base = {0, 3}; s.numBits = 33; s.bitmap = {0xAABBCCDDu, 0x80000000u};
      C::addSequenceNumberSet(&m, &s); CHECK(m.w_pos == 12 + 4 * 2);
      CHECK((bytes(m) == B{0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 33, 0xAA, 0xBB, 0xCC, 0xDD, 0x80, 0, 0, 0})); }
    // [CdrMessageBuffer] each add returns true or false: true exactly when the bytes fit.  → checked_some_iff, checked_within
    { CDRMessage_t m(6); CHECK(C::addUshort(&m, 1)); CHECK(C::addULong(&m, 2)); CHECK(m.w_pos == 6);
      CHECK(!C::addOctet(&m, 3)); CHECK(m.w_pos == 6); CHECK(m.w_pos <= m.max_size);
      CDRMessage_t n(7); CHECK(!C::addLongLong(&n, 1)); CHECK(n.w_pos == 0 && n.buffer.empty()); }
    // [AckNackSubmessageSerialization] createMessageAcknack: a default RTPS header gets the first 12 octets of the given prefix and is written first.  → createMessageAcknack_layout
    { GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = static_cast<octet>(0xA0 + i);
      SubmsgAcknack_t a = ack(true, true, false, 0); CDRMessage_t m; C::createMessageAcknack(&m, gp, &a);
      CDRMessage_t h; Header_t dh; dh.guidPrefix = gp; C::createHeader(&h, &dh);
      CHECK((B(m.buffer.begin(), m.buffer.begin() + 20) == bytes(h)));
      CHECK((B(m.buffer.begin() + 8, m.buffer.begin() + 20) == B(gp.value.begin(), gp.value.end()))); }
    // [AckNackSubmessageSerialization] createMessageAcknack: the ACKNACK submessage is built in a fresh buffer and appended after the header.  → createMessageAcknack_layout
    { GuidPrefix_t gp; SubmsgAcknack_t a = ack(false, false, true, 2), a2 = a; CDRMessage_t m; C::createMessageAcknack(&m, gp, &a);
      CDRMessage_t s; C::createSubmessageAcknack(&s, &a2);
      CHECK((B(m.buffer.begin() + 20, m.buffer.begin() + m.w_pos) == bytes(s))); CHECK(m.w_pos == 20 + s.w_pos); }
    // [AckNackSubmessageSerialization] createMessageAcknack: no step fails, so the result is true.  → createMessageAcknack_ok
    { GuidPrefix_t gp; for (size_t w = 0; w <= 8; ++w) { SubmsgAcknack_t a = ack(w & 1, w & 2, w & 4, w); CDRMessage_t m; CHECK(C::createMessageAcknack(&m, gp, &a)); } }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: the body's byte order comes from the current header flag 0.  → endian_from_old_flag_set, endian_from_old_flag_clear, body_ignores_endiannessFlag
    { for (int e = 0; e < 2; ++e) {
        SubmsgAcknack_t s = ack(true, e, false, 0); CDRMessage_t ms; C::createSubmessageAcknack(&ms, &s);
        CHECK((B(ms.buffer.end() - 4, ms.buffer.end()) == B{0x0A, 0x0B, 0x0C, 0x0D}));   // flag 0 set → BIGEND
        SubmsgAcknack_t c = ack(false, e, false, 0); CDRMessage_t mc; C::createSubmessageAcknack(&mc, &c);
        CHECK((B(mc.buffer.end() - 4, mc.buffer.end()) == B{0x0D, 0x0C, 0x0B, 0x0A})); } // clear → LITTLEEND
      SubmsgAcknack_t u = ack(true, false, false, 0); CDRMessage_t m1, m2; C::createSubmessageAcknack(&m1, &u);
      C::createSubmessageAcknack(&m2, &u);  // endian_after_update: now follows endiannessFlag (LITTLEEND)
      CHECK((B(m2.buffer.end() - 4, m2.buffer.end()) == B{0x0D, 0x0C, 0x0B, 0x0A})); }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: readerId then writerId are written first.  → body_starts_with_ids
    { SubmsgAcknack_t a = ack(true, true, false, 1); a.readerId = EntityId_t(1, 2, 3, 4); a.writerId = EntityId_t(5, 6, 7, 8);
      CDRMessage_t m; C::createSubmessageAcknack(&m, &a); CHECK((B(m.buffer.begin() + 4, m.buffer.begin() + 12) == B{1, 2, 3, 4, 5, 6, 7, 8})); }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: readerSNState is written as a SequenceNumberSet.  → readerSNState_at_8, snSetBytes_length
    { for (size_t w = 0; w <= 4; ++w) { SubmsgAcknack_t a = ack(true, true, false, w); CDRMessage_t m; C::createSubmessageAcknack(&m, &a);
        CDRMessage_t sn; C::addSequenceNumberSet(&sn, &a.readerSNState); CHECK(sn.w_pos == 12 + 4 * w);
        CHECK((B(m.buffer.begin() + 12, m.buffer.begin() + 12 + sn.w_pos) == bytes(sn))); } }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: count is written as a CDR long.  → count_last
    { SubmsgAcknack_t a = ack(true, true, false, 1); a.count = -3; CDRMessage_t m; C::createSubmessageAcknack(&m, &a);
      CHECK((B(m.buffer.end() - 4, m.buffer.end()) == B{0xFF, 0xFF, 0xFF, 0xFD})); }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: flags 0, 1 take endiannessFlag, finalFlag.  → flag0, flag1
    { for (int e = 0; e < 2; ++e) for (int f = 0; f < 2; ++f) { SubmsgAcknack_t a = ack(!e, e, f, 0); CDRMessage_t m;
        C::createSubmessageAcknack(&m, &a); CHECK(a.SubmessageHeader.flags[0] == bool(e) && a.SubmessageHeader.flags[1] == bool(f));
        CHECK(m.buffer[1] == ((e ? 1 : 0) | (f ? 2 : 0))); } }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: the remaining flags (from 2 to 7) are cleared.  → flags_high_clear, kind_unchanged
    { SubmsgAcknack_t a = ack(true, true, true, 0); CDRMessage_t m; C::createSubmessageAcknack(&m, &a);
      for (int i = 2; i < 8; ++i) { CHECK(!a.SubmessageHeader.flags[i]); }
      CHECK((m.buffer[1] & 0xFC) == 0);
      CHECK(a.SubmessageHeader.submessageId == ACKNACK && m.buffer[0] == ACKNACK); }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: the submessage header is written with the body's w_pos as length.  → createSubmessageAcknack_layout, ackBody_length
    { for (size_t w = 0; w <= 4; ++w) { SubmsgAcknack_t a = ack(true, true, false, w); CDRMessage_t m; C::createSubmessageAcknack(&m, &a);
        const unsigned body = 24 + 4 * static_cast<unsigned>(w); CHECK(m.w_pos == 4 + body);
        CHECK(m.buffer[2] == 0 && m.buffer[3] == body); CHECK(a.SubmessageHeader.submessageLength == body); } }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: the body is appended and the record keeps its new flags.  → createSubmessageAcknack_layout, createSubmessageAcknack_record
    { CDRMessage_t m; C::addOctet(&m, 0x55); SubmsgAcknack_t a = ack(false, true, true, 1); C::createSubmessageAcknack(&m, &a);
      CHECK(m.buffer[0] == 0x55 && m.buffer[1] == ACKNACK && m.w_pos == 1 + 4 + 28);
      CHECK(a.SubmessageHeader.flags[0] && a.SubmessageHeader.flags[1]); }
    // [AckNackSubmessageSerialization] createSubmessageAcknack: the result is true.  → createSubmessageAcknack_ok
    { for (size_t w = 0; w <= 8; ++w) { SubmsgAcknack_t a = ack(w & 1, w & 2, w & 4, w); CDRMessage_t m; CHECK(C::createSubmessageAcknack(&m, &a)); } }
    // @@SENTENCES@@
    DONE();
}

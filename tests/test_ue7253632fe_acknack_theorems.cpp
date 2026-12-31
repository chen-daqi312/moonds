// Unit ue7253632fe — AckNackSubmessage.lean, one block per theorem (20), against AckNackMsg.cpp.
#include "ue7253632fe_common.hpp"
static SubmsgAcknack_t mk(octet id, bool prior0, bool E, bool F, uint32_t words) {
    SubmsgAcknack_t a; a.SubmessageHeader.submessageId = id;
    for (bool& f : a.SubmessageHeader.flags) f = prior0;
    a.endiannessFlag = E; a.finalFlag = F;
    a.readerId = EntityId_t(1, 2, 3, 4); a.writerId = EntityId_t(0x11, 0x12, 0x13, 0x14);
    a.readerSNState.base.high = -2; a.readerSNState.base.low = 7;
    a.readerSNState.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) a.readerSNState.bitmap.push_back(0xABCD0000u + i);
    a.count = 0x0A0B0C0D; return a;
}
static B body(const SubmsgAcknack_t& a) {
    return cat(cat(cat(ent(a.readerId), ent(a.writerId)), encSNSet(a.readerSNState)), be32(uint32_t(a.count)));
}
static B sub(SubmsgAcknack_t a, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m(cap); C::createSubmessageAcknack(&m, &a); return bv(m);
}
static B msgOf(SubmsgAcknack_t a, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m(cap); C::createMessageAcknack(&m, prefix12(), &a); return bv(m);
}
int main() {
    for (uint32_t w = 0; w <= 3; ++w) {   // body_length: 20 + tail octets
        SubmsgAcknack_t a = mk(6, false, true, false, w);
        CHECK(body(a).size() == 20 + snTail(a.readerSNState).size());
        CHECK(sub(a).size() == 4 + body(a).size()); }
    { SubmsgAcknack_t a = mk(6, false, true, false, 1); B o = sub(a);   // body_ids_first
      CHECK(B(o.begin() + 4, o.begin() + 12) == cat(ent(a.readerId), ent(a.writerId))); }
    { SubmsgAcknack_t a = mk(6, false, true, false, 2); B o = sub(a);   // body_count_last
      size_t tail = snTail(a.readerSNState).size();
      CHECK(B(o.begin() + 4 + 16 + tail, o.end()) == be32(uint32_t(a.count))); }
    { B e = sub(mk(6, false, true, true, 1)), l = sub(mk(6, false, false, true, 1));   // body_endian_free
      CHECK(B(e.begin() + 4, e.end()) == B(l.begin() + 4, l.end())); }
    for (int E = 0; E <= 1; ++E) for (int F = 0; F <= 1; ++F) {   // flags_value, bit0, bit1, lt_4
        B o = sub(mk(6, false, E, F, 0));
        CHECK(o[1] == octet((E ? 1 : 0) + (F ? 2 : 0)));
        CHECK((o[1] % 2 == 1) == bool(E)); CHECK((o[1] / 2 % 2 == 1) == bool(F)); CHECK(o[1] < 4); }
    for (int E = 0; E <= 1; ++E) for (int F = 0; F <= 1; ++F)   // flags_ignore_prior
        CHECK(sub(mk(6, true, E, F, 1))[1] == sub(mk(6, false, E, F, 1))[1]);
    for (int E = 0; E <= 1; ++E) for (int F = 0; F <= 1; ++F) {   // flags_loop_idempotent: 8 passes == 1
        SubmsgAcknack_t a = mk(6, false, E, F, 0); a.SubmessageHeader.flags[0] = a.SubmessageHeader.flags[1] = false;
        Endianness_t t = LITTLEEND; C::acknackFlagStep(&a, &t);
        octet one = a.SubmessageHeader.flagsOctet();
        SubmsgAcknack_t b = mk(6, true, E, F, 0); Endianness_t d = C::computeAcknackFlags(&b);
        CHECK(b.SubmessageHeader.flagsOctet() == one); CHECK(d == t); }
    for (int E = 0; E <= 1; ++E) {   // declared_endian
        SubmsgAcknack_t a = mk(6, false, E, false, 0);
        CHECK(C::computeAcknackFlags(&a) == (E ? BIGEND : LITTLEEND)); }
    { SubmsgAcknack_t a = mk(6, false, true, true, 0); Endianness_t d = C::computeAcknackFlags(&a);   // bit0_declares_big
      CHECK((a.SubmessageHeader.flagsOctet() & 1) == 1 && d == BIGEND); }
    CHECK(sub(mk(0x42, false, false, false, 0))[0] == 0x42);   // subHeader_id: not overwritten
    for (uint32_t w = 0; w <= 2; ++w) {   // subHeader_length_field: big-endian body length
        SubmsgAcknack_t a = mk(6, false, true, false, w); B o = sub(a);
        CHECK(B(o.begin() + 2, o.begin() + 4) == be16(uint32_t(body(a).size()))); }
    CHECK(sub(mk(6, false, true, false, 1)).size() >= 4);   // subHeader_length: 4 octets
    for (int E = 0; E <= 1; ++E) {   // createSubmessageRef_truncated: capacity 4 keeps the header only
        SubmsgAcknack_t a = mk(6, false, E, true, 1); B o = sub(a, 4);
        SubmsgAcknack_t r = mk(6, false, E, true, 1); B full = sub(r);
        CHECK(o.size() == 4 && o == B(full.begin(), full.begin() + 4)); }
    { SubmsgAcknack_t a = mk(6, false, true, false, 1); B o = msgOf(a, 20);   // createMessageRef_header_only
      CHECK(o == rtpsHeader(prefix12())); }
    for (uint32_t w = 0; w <= 2; ++w) {   // createSubmessage_full
        SubmsgAcknack_t a = mk(6, false, true, true, w); uint32_t cap = 4 + uint32_t(body(a).size());
        B o = sub(a, cap); CHECK(o == cat(B(o.begin(), o.begin() + 4), body(a))); CHECK(o.size() == cap); }
    for (uint32_t w = 0; w <= 2; ++w) {   // createMessage_full and createMessage_length (44 + tail)
        SubmsgAcknack_t a = mk(6, false, true, false, w); SubmsgAcknack_t s = a;
        B sm = sub(s), m = msgOf(a, 24 + uint32_t(body(a).size()));
        CHECK(m == cat(rtpsHeader(prefix12()), sm));
        CHECK(m.size() == 44 + snTail(a.readerSNState).size()); }
    DONE();
}

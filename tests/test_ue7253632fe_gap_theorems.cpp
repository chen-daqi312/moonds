// Unit ue7253632fe — GapSubmessage.lean, one block per theorem (19), against GapMsg.cpp.
#include "ue7253632fe_common.hpp"
static SubmsgGap_t mk(octet id, bool prior, bool E, uint32_t words) {
    SubmsgGap_t g; g.SubmessageHeader.submessageId = id;
    for (bool& f : g.SubmessageHeader.flags) f = prior;
    g.endiannessFlag = E;
    g.readerId = EntityId_t(0x01, 0x03, 0x05, 0x04); g.writerId = EntityId_t(0x07, 0x09, 0x0B, 0x03);
    g.gapStart.high = 0; g.gapStart.low = 0xDEADBEEFu;
    g.gapList.base.high = 1; g.gapList.base.low = 0x0F0E0D0Cu; g.gapList.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) g.gapList.bitmap.push_back(0xABCD0000u + i);
    return g;
}
static B body(const SubmsgGap_t& g) {
    return cat(cat(cat(ent(g.readerId), ent(g.writerId)), encSN(g.gapStart)), encSNSet(g.gapList));
}
static B sub(SubmsgGap_t g, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m(cap); C::createSubmessageGap(&m, &g); return bv(m);
}
static B msgOf(SubmsgGap_t g, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m(cap); C::createMessageGap(&m, prefix12(), &g); return bv(m);
}
int main() {
    for (uint32_t w = 0; w <= 3; ++w) {   // body_length: 24 + tail octets
        SubmsgGap_t g = mk(8, false, true, w);
        CHECK(body(g).size() == 24 + snTail(g.gapList).size());
        CHECK(sub(g).size() == 4 + body(g).size()); }
    { SubmsgGap_t g = mk(8, false, true, 1); B o = sub(g);   // body_ids_first
      CHECK(B(o.begin() + 4, o.begin() + 12) == cat(ent(g.readerId), ent(g.writerId))); }
    { SubmsgGap_t g = mk(8, false, true, 2); B o = sub(g);   // body_after_ids: gapStart ++ gapList
      CHECK(B(o.begin() + 12, o.end()) == cat(encSN(g.gapStart), encSNSet(g.gapList))); }
    { B e = sub(mk(8, false, true, 1)), l = sub(mk(8, false, false, 1));   // body_endian_free
      CHECK(B(e.begin() + 4, e.end()) == B(l.begin() + 4, l.end())); }
    for (int E = 0; E <= 1; ++E) {   // flags_value, flags_bit0, flags_lt_2
        B o = sub(mk(8, false, E, 0));
        CHECK(o[1] == (E ? 1 : 0)); CHECK((o[1] % 2 == 1) == bool(E)); CHECK(o[1] < 2); }
    for (int E = 0; E <= 1; ++E)   // flags_ignore_prior
        CHECK(sub(mk(8, true, E, 1))[1] == sub(mk(8, false, E, 1))[1]);
    for (int E = 0; E <= 1; ++E) {   // flags_loop_idempotent: 8 passes (the creator) == 1 pass (gapFlagStep)
        SubmsgGap_t a = mk(8, false, E, 0); Endianness_t t = LITTLEEND; C::gapFlagStep(&a, &t);
        CHECK(sub(mk(8, true, E, 0))[1] == a.SubmessageHeader.flagsOctet()); }
    for (int E = 0; E <= 1; ++E) {   // declared_endian
        SubmsgGap_t g = mk(8, false, E, 0); Endianness_t t = LITTLEEND; C::gapFlagStep(&g, &t);
        CHECK(t == (E ? BIGEND : LITTLEEND)); }
    { SubmsgGap_t g = mk(8, false, true, 0); Endianness_t t = LITTLEEND; C::gapFlagStep(&g, &t);   // bit0_declares_big
      CHECK((g.SubmessageHeader.flagsOctet() & 1) == 1 && t == BIGEND && (sub(mk(8, false, true, 0))[1] & 1) == 1); }
    CHECK(sub(mk(0x42, false, false, 0))[0] == 0x42);   // subHeader_id
    for (uint32_t w = 0; w <= 2; ++w) {   // subHeader_length_field
        SubmsgGap_t g = mk(8, false, true, w); B o = sub(g);
        CHECK(B(o.begin() + 2, o.begin() + 4) == be16(uint32_t(body(g).size()))); }
    CHECK(sub(mk(8, false, true, 1)).size() >= 4);   // subHeader_length
    for (int E = 0; E <= 1; ++E) {   // createSubmessageRef_truncated
        B o = sub(mk(8, false, E, 1), 4), full = sub(mk(8, false, E, 1));
        CHECK(o.size() == 4 && o == B(full.begin(), full.begin() + 4)); }
    CHECK(msgOf(mk(8, false, true, 1), 20) == rtpsHeader(prefix12()));   // createMessageRef_header_only
    for (uint32_t w = 0; w <= 2; ++w) {   // createSubmessage_full
        SubmsgGap_t g = mk(8, false, true, w); uint32_t cap = 4 + uint32_t(body(g).size());
        B o = sub(g, cap); CHECK(o == cat(B(o.begin(), o.begin() + 4), body(g))); }
    for (uint32_t w = 0; w <= 2; ++w) {   // createMessage_full and createMessage_length (48 + tail)
        SubmsgGap_t g = mk(8, false, true, w); B sm = sub(g), m = msgOf(g, 24 + uint32_t(body(g).size()));
        CHECK(m == cat(rtpsHeader(prefix12()), sm));
        CHECK(m.size() == 48 + snTail(g.gapList).size()); }
    DONE();
}

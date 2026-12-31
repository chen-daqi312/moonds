// Unit ue7253632fe — HeartbeatSubmessage.lean, one block per theorem (21), against HeartbeatMsg.cpp.
#include "ue7253632fe_common.hpp"
static SubmsgHeartbeat_t mk(octet id, bool prior, bool E, bool F, bool L) {
    SubmsgHeartbeat_t h; h.SubmessageHeader.submessageId = id;
    for (bool& f : h.SubmessageHeader.flags) f = prior;
    h.endiannessFlag = E; h.finalFlag = F; h.livelinessFlag = L;
    h.readerId = EntityId_t(0xC1, 0xC2, 0xC3, 0xC4); h.writerId = EntityId_t(0xD1, 0xD2, 0xD3, 0xD4);
    h.firstSN.high = 0; h.firstSN.low = 7u; h.lastSN.high = 2; h.lastSN.low = 0xBEEF0000u;
    h.count = 0x12345678; return h;
}
static B body(const SubmsgHeartbeat_t& h) {
    return cat(cat(cat(cat(ent(h.readerId), ent(h.writerId)), encSN(h.firstSN)), encSN(h.lastSN)),
               be32(uint32_t(h.count)));
}
static B sub(SubmsgHeartbeat_t h, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m(cap); C::createSubmessageHeartbeat(&m, &h); return bv(m);
}
static B msgOf(SubmsgHeartbeat_t h, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m(cap); C::createMessageHeartbeat(&m, prefix12(), &h); return bv(m);
}
#define EACH_EFL for (int E = 0; E <= 1; ++E) for (int F = 0; F <= 1; ++F) for (int L = 0; L <= 1; ++L)
int main() {
    CHECK(body(mk(7, false, true, false, false)).size() == 28);   // body_length
    { SubmsgHeartbeat_t h = mk(7, false, true, false, false); B o = sub(h);   // body_ids_first
      CHECK(B(o.begin() + 4, o.begin() + 12) == cat(ent(h.readerId), ent(h.writerId))); }
    { SubmsgHeartbeat_t h = mk(7, false, true, false, false); B o = sub(h);   // body_after_ids
      CHECK(B(o.begin() + 12, o.end()) == cat(cat(encSN(h.firstSN), encSN(h.lastSN)), be32(uint32_t(h.count)))); }
    { B e = sub(mk(7, false, true, true, true)), l = sub(mk(7, false, false, true, true));   // body_endian_free
      CHECK(B(e.begin() + 4, e.end()) == B(l.begin() + 4, l.end())); }
    EACH_EFL {   // flags_value, bit0, bit1, bit2, lt_8
        B o = sub(mk(7, false, E, F, L));
        CHECK(o[1] == octet((E ? 1 : 0) + (F ? 2 : 0) + (L ? 4 : 0)));
        CHECK((o[1] % 2 == 1) == bool(E)); CHECK((o[1] / 2 % 2 == 1) == bool(F));
        CHECK((o[1] / 4 % 2 == 1) == bool(L)); CHECK(o[1] < 8); }
    EACH_EFL CHECK(sub(mk(7, true, E, F, L))[1] == sub(mk(7, false, E, F, L))[1]);   // flags_ignore_prior
    EACH_EFL {   // flags_loop_idempotent: the creator's 8 passes == one heartbeatFlagStep
        SubmsgHeartbeat_t a = mk(7, false, E, F, L); Endianness_t t = LITTLEEND; C::heartbeatFlagStep(&a, &t);
        SubmsgHeartbeat_t b = mk(7, true, E, F, L); Endianness_t d = C::computeHeartbeatFlags(&b);
        CHECK(b.SubmessageHeader.flagsOctet() == a.SubmessageHeader.flagsOctet()); CHECK(d == t); }
    EACH_EFL {   // declared_endian
        SubmsgHeartbeat_t h = mk(7, false, E, F, L);
        CHECK(C::computeHeartbeatFlags(&h) == (E ? BIGEND : LITTLEEND)); }
    for (int F = 0; F <= 1; ++F) for (int L = 0; L <= 1; ++L) {   // bit0_declares_big
        SubmsgHeartbeat_t h = mk(7, false, true, F, L); Endianness_t d = C::computeHeartbeatFlags(&h);
        CHECK((h.SubmessageHeader.flagsOctet() & 1) == 1 && d == BIGEND); }
    CHECK(sub(mk(0x42, false, false, false, false))[0] == 0x42);   // subHeader_id
    EACH_EFL { B o = sub(mk(7, false, E, F, L)); CHECK((B(o.begin() + 2, o.begin() + 4) == B{0, 28})); }   // subHeader_length_field
    CHECK(sub(mk(7, false, true, false, false)).size() >= 4);   // subHeader_length
    EACH_EFL {   // createSubmessageRef_truncated
        B o = sub(mk(7, false, E, F, L), 4), full = sub(mk(7, false, E, F, L));
        CHECK(o.size() == 4 && o == B(full.begin(), full.begin() + 4)); }
    CHECK(msgOf(mk(7, false, true, false, false), 20) == rtpsHeader(prefix12()));   // createMessageRef_header_only
    for (uint32_t cap : {32u, 33u, 100u}) {   // createSubmessage_full: any capacity of at least 32
        SubmsgHeartbeat_t h = mk(7, false, true, true, false); B o = sub(h, cap);
        CHECK(o.size() == 32 && o == cat(B(o.begin(), o.begin() + 4), body(h))); }
    for (uint32_t cap : {52u, 53u, 200u}) {   // createMessage_full and createMessage_length (exactly 52)
        SubmsgHeartbeat_t h = mk(7, false, true, false, true); B sm = sub(h), m = msgOf(h, cap);
        CHECK(m == cat(rtpsHeader(prefix12()), sm)); CHECK(m.size() == 52); }
    DONE();
}

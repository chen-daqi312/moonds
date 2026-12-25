// Unit ubbb67b4172 — HeartbeatSubmessage.lean (21 theorems), against CDRMessageCreator's
// createSubmessageHeartbeat / createMessageHeartbeat. One block per theorem, named after it.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B be32(uint32_t v) { return B{octet(v >> 24), octet(v >> 16), octet(v >> 8), octet(v)}; }
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
static B encSN(const SequenceNumber_t& s) { return cat(be32(uint32_t(s.high)), be32(s.low)); }

static SubmsgHeartbeat_t sample(bool E, bool F, bool L) {
    SubmsgHeartbeat_t h;
    h.endiannessFlag = E; h.finalFlag = F; h.livelinessFlag = L;
    h.readerId = EntityId_t(0, 0, 0, 0); h.writerId = EntityId_t(0, 0, 1, 0xC2);
    h.firstSN.high = 0; h.firstSN.low = 1; h.lastSN.high = -3; h.lastSN.low = 0xFFFFFFFE;
    h.count = -7;
    return h;
}
static B body(const SubmsgHeartbeat_t& h) {
    B b(h.readerId.value.begin(), h.readerId.value.end());
    b = cat(b, B(h.writerId.value.begin(), h.writerId.value.end()));
    return cat(cat(cat(b, encSN(h.firstSN)), encSN(h.lastSN)), be32(uint32_t(h.count)));
}
static B submsg(SubmsgHeartbeat_t h, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m; C::initCDRMsg(&m, cap); C::createSubmessageHeartbeat(&m, &h); return bytes(m);
}

int main() {
    const bool tf[2] = {false, true};

    // body_length: the body is always 28 octets.
    for (bool E : tf) for (bool F : tf) for (bool L : tf) CHECK(submsg(sample(E, F, L)).size() - 4 == 28);
    // body_ids_first: readerId then writerId lead the body.
    { B s = submsg(sample(true, false, false)); CHECK((B(s.begin() + 4, s.begin() + 12) == B{0, 0, 0, 0, 0, 0, 1, 0xC2})); }
    // body_after_ids: firstSN, lastSN, then count.
    { SubmsgHeartbeat_t h = sample(true, true, true); B s = submsg(h);
      CHECK(B(s.begin() + 12, s.end()) == cat(cat(encSN(h.firstSN), encSN(h.lastSN)), be32(uint32_t(h.count))));
      CHECK(B(s.begin() + 4, s.end()) == body(h)); }
    // body_endian_free: the body octets do not depend on endiannessFlag.
    { B b1 = submsg(sample(true, false, true)), b0 = submsg(sample(false, false, true));
      CHECK(B(b1.begin() + 4, b1.end()) == B(b0.begin() + 4, b0.end())); }

    // flags_value / flags_bit0 / flags_bit1 / flags_bit2 / flags_lt_8.
    for (bool E : tf) for (bool F : tf) for (bool L : tf) {
        B s = submsg(sample(E, F, L));
        CHECK(s[1] == (E ? 1 : 0) + (F ? 2 : 0) + (L ? 4 : 0));
        CHECK(((s[1] & 1) == 1) == E); CHECK((((s[1] >> 1) & 1) == 1) == F); CHECK((((s[1] >> 2) & 1) == 1) == L);
        CHECK(s[1] < 8);
    }
    // flags_ignore_prior: previous flags are reset before the loop.
    for (bool E : tf) for (bool F : tf) for (bool L : tf) {
        SubmsgHeartbeat_t h = sample(E, F, L); for (bool& f : h.SubmessageHeader.flags) f = true;
        CHECK(submsg(h)[1] == (E ? 1 : 0) + (F ? 2 : 0) + (L ? 4 : 0));
    }
    // flags_loop_idempotent / declared_endian: one step equals eight; E declares BIGEND, else LITTLEEND.
    for (bool E : tf) for (bool F : tf) for (bool L : tf) {
        SubmsgHeartbeat_t one = sample(E, F, L), eight = sample(E, F, L); Endianness_t e1 = BIGEND, e8 = BIGEND;
        C::heartbeatFlagStep(&one, &e1); for (int i = 0; i < 8; ++i) C::heartbeatFlagStep(&eight, &e8);
        CHECK(one.SubmessageHeader.flagsOctet() == eight.SubmessageHeader.flagsOctet() && e1 == e8);
        CHECK(e1 == (E ? BIGEND : LITTLEEND));
    }
    // bit0_declares_big: bit 0 set comes with BIGEND.
    for (bool F : tf) for (bool L : tf) {
        SubmsgHeartbeat_t h = sample(true, F, L); Endianness_t e = LITTLEEND; C::heartbeatFlagStep(&h, &e);
        CHECK((h.SubmessageHeader.flagsOctet() & 1) == 1 && e == BIGEND);
    }

    // subHeader_id: the caller's submessageId is emitted.
    { SubmsgHeartbeat_t h = sample(true, false, false); h.SubmessageHeader.submessageId = 0x44; CHECK(submsg(h)[0] == 0x44);
      CHECK(submsg(sample(true, false, false))[0] == SUBMSG_HEARTBEAT); }
    // subHeader_length_field: octets 2..3 are [0, 28].
    { B s = submsg(sample(false, true, false)); CHECK(s[2] == 0 && s[3] == 28); }
    // subHeader_length: the submessage header is 4 octets.
    { SubmsgHeartbeat_t h = sample(true, true, false); CHECK(submsg(h).size() == 4 + body(h).size()); }

    // createSubmessageRef_truncated: a 4-octet buffer refuses the body; only the header remains.
    for (bool F : tf) for (bool L : tf)
        CHECK((submsg(sample(true, F, L), RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) ==
               B{SUBMSG_HEARTBEAT, octet(1 + (F ? 2 : 0) + (L ? 4 : 0)), 0, 28}));
    // createSubmessage_full: with capacity >= 32 the submessage is header ++ body.
    { SubmsgHeartbeat_t h = sample(true, false, true);
      CHECK(submsg(h, 32) == cat(B{SUBMSG_HEARTBEAT, 5, 0, 28}, body(h)));
      CHECK(submsg(h, 31).size() == 4); }
    // --- createMessageHeartbeat ---
    GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x90 + i);
    const B rtps = cat(B{'R', 'T', 'P', 'S', 2, 1, 0, 0}, B(gp.value.begin(), gp.value.end()));
    auto message = [&](SubmsgHeartbeat_t h, uint32_t cap) {
        CDRMessage_t m; C::initCDRMsg(&m, cap); C::createMessageHeartbeat(&m, gp, &h); return bytes(m);
    };
    // createMessageRef_header_only: the 20-octet buffer refuses the submessage: only the RTPS header.
    for (bool F : tf) for (bool L : tf) CHECK(message(sample(true, F, L), RTPSMESSAGE_HEADER_SIZE) == rtps);
    // createMessage_full: with capacity >= 52 the message is RTPS header ++ submessage header ++ body.
    { SubmsgHeartbeat_t h = sample(false, true, true);
      CHECK(message(h, 52) == cat(cat(rtps, B{SUBMSG_HEARTBEAT, 6, 0, 28}), body(h)));
      CHECK(message(h, 51) == rtps); }
    // createMessage_length: a full Heartbeat message is exactly 52 octets.
    for (bool E : tf) for (bool F : tf) for (bool L : tf) {
        CHECK(message(sample(E, F, L), 52).size() == 52); CHECK(message(sample(E, F, L), RTPSMESSAGE_MAX_SIZE).size() == 52); }
    DONE();
}

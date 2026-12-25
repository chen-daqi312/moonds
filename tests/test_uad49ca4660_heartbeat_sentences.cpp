// Unit uad49ca4660 — HeartbeatSubmessage.lean (21 theorems): createSubmessageHeartbeat / createMessageHeartbeat.
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static B be32(uint32_t n) { return B{octet(n >> 24), octet(n >> 16), octet(n >> 8), octet(n)}; }
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
static B encSN(const SequenceNumber_t& s) { return cat(be32(static_cast<uint32_t>(s.high)), be32(s.low)); }
static B ids(const EntityId_t& e) { return B(e.value.begin(), e.value.end()); }

static SubmsgHeartbeat_t sample(bool E, bool F, bool L) {
    SubmsgHeartbeat_t h;
    h.endiannessFlag = E; h.finalFlag = F; h.livelinessFlag = L;
    h.readerId = EntityId_t(0x11, 0x12, 0x13, 0x14);
    h.writerId = EntityId_t(0x21, 0x22, 0x23, 0x24);
    h.firstSN.high = 0; h.firstSN.low = 1;
    h.lastSN.high = -2; h.lastSN.low = 0xDEADBEEFu;
    h.count = 0x01020304;
    return h;
}
static B subBytes(SubmsgHeartbeat_t h) { CDRMessage_t m; C::createSubmessageHeartbeat(&m, &h); return m.buffer; }
static B bodyOf(SubmsgHeartbeat_t h) { B s = subBytes(h); return B(s.begin() + 4, s.end()); }
static octet flagsOf(SubmsgHeartbeat_t h) { return subBytes(h)[1]; }

int main() {
    const bool tf[2] = {false, true};
    // body_length: always 28 octets.
    for (bool E : tf) for (bool F : tf) for (bool L : tf) CHECK(bodyOf(sample(E, F, L)).size() == 28);
    { SubmsgHeartbeat_t h = sample(true, false, false); B b = bodyOf(h);
      // body_ids_first: readerId then writerId.
      CHECK((B(b.begin(), b.begin() + 8) == cat(ids(h.readerId), ids(h.writerId))));
      // body_after_ids: firstSN, lastSN, count, in that order.
      CHECK((B(b.begin() + 8, b.end()) == cat(cat(encSN(h.firstSN), encSN(h.lastSN)), be32(0x01020304u)))); }
    // body_endian_free: the body does not depend on endiannessFlag.
    CHECK(bodyOf(sample(true, true, false)) == bodyOf(sample(false, true, false)));
    for (bool E : tf) for (bool F : tf) for (bool L : tf) {
        octet f = flagsOf(sample(E, F, L));
        // flags_value: BIT(0) iff E, BIT(1) iff F, BIT(2) iff L.
        CHECK(f == (E ? 1 : 0) + (F ? 2 : 0) + (L ? 4 : 0));
        // flags_bit0 / flags_bit1 / flags_bit2.
        CHECK(((f & 1) == 1) == E && (((f >> 1) & 1) == 1) == F && (((f >> 2) & 1) == 1) == L);
        // flags_lt_8: no bit above bit 2.
        CHECK(f < 8);
        // flags_ignore_prior: previous flags are reset.
        SubmsgHeartbeat_t p = sample(E, F, L); for (bool& x : p.SubmessageHeader.flags) x = true;
        CHECK(flagsOf(p) == f);
        // flags_loop_idempotent: eight passes equal one.
        SubmsgHeartbeat_t a = sample(E, F, L), b = sample(E, F, L);
        Endianness_t ea = BIGEND, eb = BIGEND;
        C::heartbeatFlagStep(&a, &ea);
        for (int i = 0; i < 8; ++i) C::heartbeatFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == b.SubmessageHeader.flagsOctet() && ea == eb);
        // declared_endian: E declares BIGEND, otherwise LITTLEEND.
        CHECK(ea == (E ? BIGEND : LITTLEEND));
        // bit0_declares_big: with E, bit 0 is set and the declared order is BIGEND.
        if (E) CHECK((a.SubmessageHeader.flagsOctet() & 1) == 1 && ea == BIGEND);
    }
    // subHeader_id: the caller-supplied id is emitted.
    { SubmsgHeartbeat_t h = sample(true, false, false); h.SubmessageHeader.submessageId = 0x33;
      CHECK(subBytes(h)[0] == 0x33); CHECK(subBytes(sample(true, false, false))[0] == HEARTBEAT); }
    // subHeader_length_field: the length octets are [0, 28].
    { B s = subBytes(sample(true, true, true)); CHECK(s[2] == 0 && s[3] == 28); }
    // subHeader_length: 4 octets of header before the 28-octet body.
    CHECK(subBytes(sample(false, false, true)).size() == 32);
    GuidPrefix_t pfx; for (int i = 0; i < 12; ++i) pfx.value[i] = static_cast<octet>(i * 3);
    const B rtps = cat(B{82, 84, 80, 83, 2, 1, 0, 0}, B(pfx.value.begin(), pfx.value.end()));
    // createSubmessageRef_truncated: a 4-octet buffer keeps only the header.
    { SubmsgHeartbeat_t h = sample(true, true, false); CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
      C::createSubmessageHeartbeat(&m, &h);
      CHECK((m.buffer == B{HEARTBEAT, 3, 0, 28})); }
    // createMessageRef_header_only: a 20-octet buffer keeps only the RTPS header.
    { SubmsgHeartbeat_t h = sample(true, true, false); CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_HEADER_SIZE);
      C::createMessageHeartbeat(&m, pfx, &h);
      CHECK(m.buffer == rtps); }
    // createSubmessage_full: capacity >= 32 gives header ++ body (exactly 32 is enough).
    { SubmsgHeartbeat_t h = sample(true, false, true); CDRMessage_t m; C::initCDRMsg(&m, 32);
      C::createSubmessageHeartbeat(&m, &h);
      CHECK(m.buffer == cat(B{HEARTBEAT, 5, 0, 28}, bodyOf(sample(true, false, true)))); }
    // createMessage_full / createMessage_length: capacity >= 52 gives header ++ subheader ++ body, 52 octets.
    for (uint32_t cap : {52u, 100u, 2048u}) {
        SubmsgHeartbeat_t h = sample(true, true, true); CDRMessage_t m; C::initCDRMsg(&m, cap);
        CHECK(C::createMessageHeartbeat(&m, pfx, &h));
        CHECK(m.buffer == cat(rtps, subBytes(sample(true, true, true))));
        CHECK(m.w_pos == 52 && m.length == 52);
    }
    DONE();
}

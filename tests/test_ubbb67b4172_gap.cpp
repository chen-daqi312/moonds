// Unit ubbb67b4172 — GapSubmessage.lean (19 theorems), against CDRMessageCreator's
// createSubmessageGap / createMessageGap. One block per theorem, named after it.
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

static SubmsgGap_t sample(bool E, size_t words) {
    SubmsgGap_t g;
    g.endiannessFlag = E;
    g.readerId = EntityId_t(9, 8, 7, 0x04); g.writerId = EntityId_t(6, 5, 4, 0x03);
    g.gapStart.high = 0; g.gapStart.low = 17;
    g.gapList.base.high = -2; g.gapList.base.low = 0xCAFEBABE;
    g.gapList.numBits = uint32_t(32 * words);
    for (size_t i = 0; i < words; ++i) g.gapList.bitmap.push_back(0x0F0F0000u + uint32_t(i));
    return g;
}
static B tail(const SubmsgGap_t& g) {
    B t = be32(g.gapList.numBits);
    for (uint32_t w : g.gapList.bitmap) t = cat(t, be32(w));
    return t;
}
static B encSNSet(const SubmsgGap_t& g) { return cat(encSN(g.gapList.base), tail(g)); }
static B body(const SubmsgGap_t& g) {
    B b(g.readerId.value.begin(), g.readerId.value.end());
    b = cat(b, B(g.writerId.value.begin(), g.writerId.value.end()));
    return cat(cat(b, encSN(g.gapStart)), encSNSet(g));
}
static B submsg(SubmsgGap_t g, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m; C::initCDRMsg(&m, cap); C::createSubmessageGap(&m, &g); return bytes(m);
}

int main() {
    const bool tf[2] = {false, true};

    // body_length: the body is 24 + tail octets.
    for (size_t w = 0; w < 3; ++w) { SubmsgGap_t g = sample(true, w); CHECK(submsg(g).size() - 4 == 24 + tail(g).size()); }
    // body_ids_first: readerId then writerId lead the body.
    { B s = submsg(sample(true, 1)); CHECK((B(s.begin() + 4, s.begin() + 12) == B{9, 8, 7, 4, 6, 5, 4, 3})); }
    // body_after_ids: after the ids come gapStart then gapList (no count field).
    { SubmsgGap_t g = sample(false, 2); B s = submsg(g);
      CHECK(B(s.begin() + 12, s.end()) == cat(encSN(g.gapStart), encSNSet(g))); CHECK(B(s.begin() + 4, s.end()) == body(g)); }
    // body_endian_free: the body octets do not depend on endiannessFlag.
    { B b1 = submsg(sample(true, 1)), b0 = submsg(sample(false, 1)); CHECK(B(b1.begin() + 4, b1.end()) == B(b0.begin() + 4, b0.end())); }

    // flags_value / flags_bit0 / flags_lt_2: flags = E ? 1 : 0; Gap has no other flag.
    for (bool E : tf) { B s = submsg(sample(E, 0)); CHECK(s[1] == (E ? 1 : 0)); CHECK(((s[1] & 1) == 1) == E); CHECK(s[1] < 2); }
    // flags_ignore_prior: previous flags are reset before the loop.
    for (bool E : tf) { SubmsgGap_t g = sample(E, 0); for (bool& f : g.SubmessageHeader.flags) f = true; CHECK(submsg(g)[1] == (E ? 1 : 0)); }
    // flags_loop_idempotent / declared_endian: one step equals eight; E declares BIGEND, else LITTLEEND.
    for (bool E : tf) {
        SubmsgGap_t one = sample(E, 0), eight = sample(E, 0); Endianness_t e1 = BIGEND, e8 = BIGEND;
        C::gapFlagStep(&one, &e1); for (int i = 0; i < 8; ++i) C::gapFlagStep(&eight, &e8);
        CHECK(one.SubmessageHeader.flagsOctet() == eight.SubmessageHeader.flagsOctet() && e1 == e8);
        CHECK(e1 == (E ? BIGEND : LITTLEEND));
    }
    // bit0_declares_big: bit 0 set comes with BIGEND.
    { SubmsgGap_t g = sample(true, 0); Endianness_t e = LITTLEEND; C::gapFlagStep(&g, &e);
      CHECK(g.SubmessageHeader.flagsOctet() == 1 && e == BIGEND); }

    // subHeader_id: the caller's submessageId is emitted.
    { SubmsgGap_t g = sample(true, 0); g.SubmessageHeader.submessageId = 0x33; CHECK(submsg(g)[0] == 0x33);
      CHECK(submsg(sample(true, 0))[0] == SUBMSG_GAP); }
    // subHeader_length_field: octets 2..3 are the body length, big-endian.
    { SubmsgGap_t g = sample(true, 3); B s = submsg(g); size_t n = body(g).size();
      CHECK(s[2] == octet(n / 256 % 256) && s[3] == octet(n % 256)); }
    // subHeader_length: the submessage header is 4 octets.
    { SubmsgGap_t g = sample(false, 1); CHECK(submsg(g).size() == 4 + body(g).size()); }

    // createSubmessageRef_truncated: a 4-octet buffer refuses the body; only the header remains.
    for (size_t w = 0; w < 3; ++w) { SubmsgGap_t g = sample(true, w); size_t n = body(g).size();
      CHECK((submsg(g, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) == B{SUBMSG_GAP, 1, octet(n / 256), octet(n % 256)})); }
    // createSubmessage_full: with capacity >= 4 + body the submessage is header ++ body.
    { SubmsgGap_t g = sample(false, 1); size_t n = body(g).size();
      CHECK(submsg(g, uint32_t(4 + n)) == cat(B{SUBMSG_GAP, 0, octet(n / 256), octet(n % 256)}, body(g)));
      CHECK(submsg(g, uint32_t(3 + n)).size() == 4); }
    // --- createMessageGap ---
    GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x70 + i);
    const B rtps = cat(B{'R', 'T', 'P', 'S', 2, 1, 0, 0}, B(gp.value.begin(), gp.value.end()));
    auto message = [&](SubmsgGap_t g, uint32_t cap) {
        CDRMessage_t m; C::initCDRMsg(&m, cap); C::createMessageGap(&m, gp, &g); return bytes(m);
    };
    // createMessageRef_header_only: the 20-octet buffer refuses the submessage: only the RTPS header.
    for (size_t w = 0; w < 3; ++w) CHECK(message(sample(true, w), RTPSMESSAGE_HEADER_SIZE) == rtps);
    // createMessage_full: with capacity >= 24 + body the message is RTPS header ++ submessage header ++ body.
    { SubmsgGap_t g = sample(true, 2); size_t n = body(g).size();
      CHECK(message(g, uint32_t(24 + n)) == cat(cat(rtps, B{SUBMSG_GAP, 1, octet(n / 256), octet(n % 256)}), body(g)));
      CHECK(message(g, uint32_t(23 + n)) == rtps); }
    // createMessage_length: a full Gap message is 48 + tail octets.
    for (size_t w = 0; w < 4; ++w) { SubmsgGap_t g = sample(false, w);
      CHECK(message(g, RTPSMESSAGE_MAX_SIZE).size() == 48 + tail(g).size()); }
    DONE();
}

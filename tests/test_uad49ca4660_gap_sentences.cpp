// Unit uad49ca4660 — GapSubmessage.lean (19 theorems): createSubmessageGap / createMessageGap.
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static B be32(uint32_t n) { return B{octet(n >> 24), octet(n >> 16), octet(n >> 8), octet(n)}; }
static B encSN(const SequenceNumber_t& s) { B r = be32(static_cast<uint32_t>(s.high)), l = be32(s.low); r.insert(r.end(), l.begin(), l.end()); return r; }
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
static B ids(const EntityId_t& e) { return B(e.value.begin(), e.value.end()); }
// The bitmap tail of the gap list: numBits then one 32-bit word per bitmap entry.
static B tail(const SequenceNumberSet_t& s) { B t = be32(s.numBits); for (uint32_t w : s.bitmap) t = cat(t, be32(w)); return t; }

static SubmsgGap_t sample(bool E, size_t words) {
    SubmsgGap_t g;
    g.endiannessFlag = E;
    g.readerId = EntityId_t(1, 2, 3, 4);
    g.writerId = EntityId_t(5, 6, 7, 8);
    g.gapStart.high = -1; g.gapStart.low = 0x01020304u;   // negative high: two's complement on the wire
    g.gapList.base.high = 0; g.gapList.base.low = 10;
    g.gapList.numBits = static_cast<uint32_t>(32 * words);
    for (size_t i = 0; i < words; ++i) g.gapList.bitmap.push_back(0xA0000000u + static_cast<uint32_t>(i));
    return g;
}
static B subBytes(SubmsgGap_t g) { CDRMessage_t m; C::createSubmessageGap(&m, &g); return m.buffer; }
static B bodyOf(SubmsgGap_t g) { B s = subBytes(g); return B(s.begin() + 4, s.end()); }
static octet flagsOf(SubmsgGap_t g) { return subBytes(g)[1]; }

int main() {
    for (size_t words = 0; words <= 3; ++words) {
        SubmsgGap_t g = sample(true, words);
        B body = bodyOf(g), t = tail(g.gapList);
        // body_length: 24 + tail octets.
        CHECK(body.size() == 24 + t.size());
        // body_ids_first: readerId then writerId.
        CHECK((B(body.begin(), body.begin() + 8) == cat(ids(g.readerId), ids(g.writerId))));
        // body_after_ids: gapStart, then the gap list (base ++ tail).
        CHECK((B(body.begin() + 8, body.end()) == cat(cat(encSN(g.gapStart), encSN(g.gapList.base)), t)));
        // body_endian_free: the body octets do not depend on endiannessFlag.
        CHECK(bodyOf(sample(false, words)) == body);
    }
    // flags_value: BIT(0) iff E, nothing else.
    CHECK(flagsOf(sample(true, 1)) == 1 && flagsOf(sample(false, 1)) == 0);
    // flags_bit0: bit 0 set exactly when endiannessFlag.
    CHECK((flagsOf(sample(true, 1)) & 1) == 1 && (flagsOf(sample(false, 1)) & 1) == 0);
    // flags_lt_2: no bit above bit 0.
    CHECK(flagsOf(sample(true, 2)) < 2 && flagsOf(sample(false, 2)) < 2);
    // flags_ignore_prior: the caller's previous flags are reset.
    { SubmsgGap_t g = sample(false, 1); for (bool& f : g.SubmessageHeader.flags) f = true;
      CHECK(flagsOf(g) == 0);
      SubmsgGap_t h = sample(true, 1); for (bool& f : h.SubmessageHeader.flags) f = true;
      CHECK(flagsOf(h) == 1); }
    // flags_loop_idempotent: eight passes equal one.
    for (bool E : {false, true}) {
        SubmsgGap_t a = sample(E, 0), b = sample(E, 0);
        Endianness_t ea = BIGEND, eb = BIGEND;
        C::gapFlagStep(&a, &ea);
        for (int i = 0; i < 8; ++i) C::gapFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == b.SubmessageHeader.flagsOctet() && ea == eb);
    }
    // declared_endian: E declares BIGEND, otherwise LITTLEEND.
    { SubmsgGap_t g = sample(true, 0); Endianness_t e = LITTLEEND; C::gapFlagStep(&g, &e); CHECK(e == BIGEND);
      SubmsgGap_t h = sample(false, 0); Endianness_t f = BIGEND; C::gapFlagStep(&h, &f); CHECK(f == LITTLEEND); }
    // bit0_declares_big: bit 0 set comes with BIGEND here (the receiver reads bit 0 = 1 as little).
    { SubmsgGap_t g = sample(true, 0); Endianness_t e = LITTLEEND; C::gapFlagStep(&g, &e);
      CHECK((g.SubmessageHeader.flagsOctet() & 1) == 1 && e == BIGEND); }
    // subHeader_id: the caller-supplied id is emitted, not forced to GAP.
    { SubmsgGap_t g = sample(true, 1); g.SubmessageHeader.submessageId = 0x42; CHECK(subBytes(g)[0] == 0x42);
      SubmsgGap_t h = sample(true, 1); h.SubmessageHeader.submessageId = GAP; CHECK(subBytes(h)[0] == 0x08); }
    // subHeader_length_field: the length field is the body length (big-endian).
    { SubmsgGap_t g = sample(true, 2); B s = subBytes(g); size_t n = s.size() - 4;
      CHECK(s[2] == octet(n >> 8) && s[3] == octet(n)); }
    // subHeader_length: the submessage header is 4 octets (body starts at offset 4).
    { SubmsgGap_t g = sample(true, 1); CHECK(subBytes(g).size() == 4 + 24 + tail(g.gapList).size()); }
    GuidPrefix_t pfx; for (int i = 0; i < 12; ++i) pfx.value[i] = static_cast<octet>(0xC0 + i);
    const B rtps = cat(B{82, 84, 80, 83, 2, 1, 0, 0}, B(pfx.value.begin(), pfx.value.end()));
    // createSubmessageRef_truncated: a 4-octet buffer refuses the body; only the header remains.
    { SubmsgGap_t g = sample(true, 1); CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
      C::createSubmessageGap(&m, &g);
      B full = subBytes(sample(true, 1));
      CHECK(m.w_pos == 4 && (m.buffer == B(full.begin(), full.begin() + 4))); }
    // createMessageRef_header_only: a 20-octet buffer refuses the submessage; only the RTPS header remains.
    { SubmsgGap_t g = sample(true, 1); CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_HEADER_SIZE);
      C::createMessageGap(&m, pfx, &g);
      CHECK(m.w_pos == 20 && m.buffer == rtps); }
    // createSubmessage_full: with room, the submessage is header ++ body.
    { SubmsgGap_t g = sample(true, 2); B s = subBytes(g);
      B hdr{GAP, 1, octet((s.size() - 4) >> 8), octet(s.size() - 4)};
      g = sample(true, 2); CHECK(s == cat(hdr, bodyOf(g))); }
    // createMessage_full and createMessage_length: header ++ submessage header ++ body, 48 + tail.
    for (size_t words = 0; words <= 3; ++words) {
        SubmsgGap_t g = sample(true, words); CDRMessage_t m;
        CHECK(C::createMessageGap(&m, pfx, &g));
        CHECK(m.buffer == cat(rtps, subBytes(sample(true, words))));
        CHECK(m.w_pos == 48 + tail(sample(true, words).gapList).size() && m.length == m.w_pos);
    }
    DONE();
}

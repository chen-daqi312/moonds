// Unit ubbb67b4172 — AckNackSubmessage.lean (20 theorems), against CDRMessageCreator's
// createSubmessageAcknack / createMessageAcknack. One block per theorem, named after it.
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

static SubmsgAcknack_t sample(bool E, bool F, size_t words) {
    SubmsgAcknack_t a;
    a.endiannessFlag = E; a.finalFlag = F;
    a.readerId = EntityId_t(1, 2, 3, 0x07); a.writerId = EntityId_t(4, 5, 6, 0x02);
    a.readerSNState.base.high = 3; a.readerSNState.base.low = 0x01020304;
    a.readerSNState.numBits = uint32_t(32 * words);
    for (size_t i = 0; i < words; ++i) a.readerSNState.bitmap.push_back(0xA0000000u + uint32_t(i));
    a.count = -5;  // int32, stored as its 32-bit two's complement
    return a;
}
static B tail(const SubmsgAcknack_t& a) {
    B t = be32(a.readerSNState.numBits);
    for (uint32_t w : a.readerSNState.bitmap) t = cat(t, be32(w));
    return t;
}
static B body(const SubmsgAcknack_t& a) {
    B b(a.readerId.value.begin(), a.readerId.value.end());
    b = cat(b, B(a.writerId.value.begin(), a.writerId.value.end()));
    b = cat(cat(b, encSN(a.readerSNState.base)), tail(a));
    return cat(b, be32(uint32_t(a.count)));
}
static B submsg(SubmsgAcknack_t a, uint32_t cap = RTPSMESSAGE_MAX_SIZE) {
    CDRMessage_t m; C::initCDRMsg(&m, cap); C::createSubmessageAcknack(&m, &a); return bytes(m);
}
static octet flagsEF(bool E, bool F) {
    SubmsgAcknack_t a = sample(E, F, 0); Endianness_t e = BIGEND;
    for (bool& f : a.SubmessageHeader.flags) f = false;
    for (int i = 0; i < 8; ++i) C::acknackFlagStep(&a, &e);
    return a.SubmessageHeader.flagsOctet();
}

int main() {
    const bool tf[2] = {false, true};

    // body_length: the body is 20 + tail octets.
    for (size_t w = 0; w < 3; ++w) { SubmsgAcknack_t a = sample(true, false, w); CHECK(submsg(a).size() - 4 == 20 + tail(a).size()); }
    // body_ids_first: readerId then writerId lead the body.
    { B s = submsg(sample(true, true, 1)); CHECK((B(s.begin() + 4, s.begin() + 12) == B{1, 2, 3, 7, 4, 5, 6, 2})); }
    // body_count_last: after the 8 id octets, the 8-octet base and the tail comes count (be32).
    { SubmsgAcknack_t a = sample(false, false, 2); B s = submsg(a); B b(s.begin() + 4, s.end());
      CHECK(B(b.begin() + 16 + tail(a).size(), b.end()) == be32(uint32_t(a.count))); CHECK(b == body(a)); }
    // body_endian_free: the body octets do not depend on endiannessFlag.
    { B b1 = submsg(sample(true, false, 1)), b0 = submsg(sample(false, false, 1)); CHECK(B(b1.begin() + 4, b1.end()) == B(b0.begin() + 4, b0.end())); }

    // flags_value: flags = (E ? 1 : 0) + (F ? 2 : 0), both in flagsEF and in the emitted header.
    for (bool E : tf) for (bool F : tf) { octet v = octet((E ? 1 : 0) + (F ? 2 : 0));
        CHECK(flagsEF(E, F) == v); CHECK(submsg(sample(E, F, 0))[1] == v); }
    // flags_bit0: bit 0 is set exactly when E.
    for (bool E : tf) for (bool F : tf) CHECK(((flagsEF(E, F) % 2) == 1) == E);
    // flags_bit1: bit 1 is set exactly when F.
    for (bool E : tf) for (bool F : tf) CHECK(((flagsEF(E, F) / 2 % 2) == 1) == F);
    // flags_lt_4: no bit above bit 1 is ever set.
    for (bool E : tf) for (bool F : tf) CHECK(flagsEF(E, F) < 4);
    // flags_ignore_prior: the caller's previous flags are reset before the loop.
    for (bool E : tf) for (bool F : tf) { SubmsgAcknack_t a = sample(E, F, 0); for (bool& f : a.SubmessageHeader.flags) f = true;
        CHECK(submsg(a)[1] == octet((E ? 1 : 0) + (F ? 2 : 0))); }
    // flags_loop_idempotent: eight passes equal one pass from (0, BIGEND).
    for (bool E : tf) for (bool F : tf) {
        SubmsgAcknack_t one = sample(E, F, 0), eight = sample(E, F, 0); Endianness_t e1 = BIGEND, e8 = BIGEND;
        C::acknackFlagStep(&one, &e1); for (int i = 0; i < 8; ++i) C::acknackFlagStep(&eight, &e8);
        CHECK(one.SubmessageHeader.flagsOctet() == eight.SubmessageHeader.flagsOctet() && e1 == e8);
    }
    // declared_endian: E declares BIGEND, otherwise LITTLEEND.
    for (bool E : tf) for (bool F : tf) { SubmsgAcknack_t a = sample(E, F, 0); Endianness_t e = BIGEND;
        for (int i = 0; i < 8; ++i) C::acknackFlagStep(&a, &e);
        CHECK(e == (E ? BIGEND : LITTLEEND)); }
    // bit0_declares_big: bit 0 set comes with BIGEND (the opposite of the receiver's reading).
    for (bool F : tf) { SubmsgAcknack_t a = sample(true, F, 0); Endianness_t e = LITTLEEND; C::acknackFlagStep(&a, &e);
        CHECK(a.SubmessageHeader.flagsOctet() % 2 == 1 && e == BIGEND); }

    // subHeader_id: the caller's submessageId is emitted, not overwritten.
    { SubmsgAcknack_t a = sample(true, false, 0); a.SubmessageHeader.submessageId = 0x44; CHECK(submsg(a)[0] == 0x44);
      CHECK(submsg(sample(true, false, 0))[0] == SUBMSG_ACKNACK); }
    // subHeader_length_field: octets 2..3 are the body length, big-endian.
    { SubmsgAcknack_t a = sample(true, true, 3); B s = submsg(a); size_t n = body(a).size();
      CHECK(s[2] == octet(n / 256 % 256) && s[3] == octet(n % 256)); }
    // subHeader_length: the submessage header is 4 octets.
    { SubmsgAcknack_t a = sample(false, true, 1); CHECK(submsg(a).size() == 4 + body(a).size()); }

    // createSubmessageRef_truncated: a 4-octet buffer refuses the body; only the header remains.
    for (size_t w = 0; w < 3; ++w) { SubmsgAcknack_t a = sample(true, true, w); size_t n = body(a).size();
      CHECK((submsg(a, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) == B{SUBMSG_ACKNACK, 3, octet(n / 256), octet(n % 256)})); }
    // createSubmessage_full: with capacity >= 4 + body the submessage is header ++ body.
    { SubmsgAcknack_t a = sample(false, true, 1); size_t n = body(a).size();
      CHECK(submsg(a, uint32_t(4 + n)) == cat(B{SUBMSG_ACKNACK, 2, octet(n / 256), octet(n % 256)}, body(a)));
      CHECK(submsg(a, uint32_t(3 + n)).size() == 4); }

    // --- createMessageAcknack ---
    GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x50 + i);
    const B rtps = cat(B{'R', 'T', 'P', 'S', 2, 1, 0, 0}, B(gp.value.begin(), gp.value.end()));
    auto message = [&](SubmsgAcknack_t a, uint32_t cap) {
        CDRMessage_t m; C::initCDRMsg(&m, cap); C::createMessageAcknack(&m, gp, &a); return bytes(m);
    };
    // createMessageRef_header_only: the 20-octet buffer refuses the submessage: only the RTPS header.
    for (size_t w = 0; w < 3; ++w) CHECK(message(sample(true, false, w), RTPSMESSAGE_HEADER_SIZE) == rtps);
    // createMessage_full: with capacity >= 24 + body the message is RTPS header ++ submessage header ++ body.
    { SubmsgAcknack_t a = sample(true, false, 2); size_t n = body(a).size();
      CHECK(message(a, uint32_t(24 + n)) == cat(cat(rtps, B{SUBMSG_ACKNACK, 1, octet(n / 256), octet(n % 256)}), body(a)));
      CHECK(message(a, uint32_t(23 + n)) == rtps); }
    // createMessage_length: a full AckNack message is 44 + tail octets.
    for (size_t w = 0; w < 4; ++w) { SubmsgAcknack_t a = sample(false, true, w);
      CHECK(message(a, RTPSMESSAGE_MAX_SIZE).size() == 44 + tail(a).size()); }
    DONE();
}

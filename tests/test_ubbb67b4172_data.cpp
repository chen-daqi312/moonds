// Unit ubbb67b4172 — DataSubmessageSerialization.lean (60 theorems: 23 statements plus their
// sentence_* restatements), against CDRMessageCreator's createSubmessageData / createMessageData.
// hdrBytes and subHdrBytes are parameters of the theory, so they are taken from createHeader and
// createSubmessageHeader; the body is checked against an independent model of dataBody.
#include <algorithm>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
// u16 e x
static B u16(Endianness_t e, uint32_t x) {
    octet hi = octet(x / 256 % 256), lo = octet(x % 256);
    return e == BIGEND ? B{hi, lo} : B{lo, hi};
}
static B ids(const EntityId_t& i) { return B(i.value.begin(), i.value.end()); }
static B paramsBytes(Endianness_t e, const std::vector<Parameter_t>& ps) {
    B b; for (const Parameter_t& p : ps) b = cat(cat(cat(b, u16(e, p.pid)), u16(e, uint32_t(p.value.size()))), p.value);
    return b;
}
static size_t paramsSize(const std::vector<Parameter_t>& ps) { size_t n = 0; for (auto& p : ps) n += 4 + p.value.size(); return n; }

// The model of the theory's definitions.
static Endianness_t bodyEndian(const SubmsgData_t& D) { return D.SubmessageHeader.flags[0] ? BIGEND : LITTLEEND; }
static B fixedPart(const SubmsgData_t& D) {
    Endianness_t e = bodyEndian(D);
    return cat(cat(cat(u16(e, 0), u16(e, RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG)), ids(D.readerId)), ids(D.writerId));
}
static B qosPart(const SubmsgData_t& D) {
    if (!D.SubmessageHeader.flags[1]) return B();
    Endianness_t e = bodyEndian(D);
    return cat(cat(paramsBytes(e, D.inlineQos), u16(e, PID_SENTINEL)), u16(e, 0));
}
static B payloadPart(const SubmsgData_t& D) {
    const bool* f = D.SubmessageHeader.flags;
    if (!(f[2] || f[3])) return B();
    B p = D.serializedPayload;
    if (bodyEndian(D) != DEFAULT_ENDIAN) std::reverse(p.begin(), p.end());
    return p;
}
static B dataBody(const SubmsgData_t& D) { return cat(cat(fixedPart(D), qosPart(D)), payloadPart(D)); }

// subHdrBytes / hdrBytes, from the creator itself.
static B subHdrBytes(SubmessageHeader_t h, size_t len) {
    CDRMessage_t m; C::initCDRMsg(&m); C::createSubmessageHeader(&m, &h, uint16_t(len)); return bytes(m);
}
static B hdrBytes(const GuidPrefix_t& gp) {
    Header_t h; h.guidPrefix = gp; CDRMessage_t m; C::createHeader(&m, &h); return bytes(m);
}

static SubmsgData_t sample(bool f0, bool f1, bool f2, bool f3) {
    SubmsgData_t D;
    bool* f = D.SubmessageHeader.flags; f[0] = f0; f[1] = f1; f[2] = f2; f[3] = f3;
    D.readerId = EntityId_t(0x11, 0x12, 0x13, 0x04); D.writerId = EntityId_t(0x21, 0x22, 0x23, 0x03);
    D.writerSN.high = 0; D.writerSN.low = 42;
    Parameter_t a; a.pid = 0x0070; a.value = B{1, 2, 3, 4};
    Parameter_t b; b.pid = 0x8001; b.value = B{9, 8, 7, 6, 5, 4, 3, 2};
    D.inlineQos = {a, b};
    D.serializedPayload = B{0, 1, 0, 0, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE};
    return D;
}
// createSubmessageData(msg, D): returns the appended bytes and the result.
static B createSub(const B& pre, SubmsgData_t D, bool* ok = nullptr) {
    CDRMessage_t m; C::initCDRMsg(&m);
    if (!pre.empty()) C::addData(&m, pre.data(), uint32_t(pre.size()));
    bool r = C::createSubmessageData(&m, &D);
    if (ok) *ok = r;
    return bytes(m);
}
static B bodyOf(const SubmsgData_t& D) { B s = createSub(B(), D); return B(s.begin() + 4, s.end()); }

int main() {
    const bool tf[2] = {false, true};
    // every flag combination of flags 0..3
    std::vector<SubmsgData_t> all;
    for (bool a : tf) for (bool b : tf) for (bool c : tf) for (bool d : tf) all.push_back(sample(a, b, c, d));

    // u16_length: a ushort is two octets in either order.
    for (Endianness_t e : {BIGEND, LITTLEEND}) CHECK(u16(e, 0xBEEF).size() == 2);
    // paramsBytes_length: the parameters take sum(4 + value length) octets.
    { SubmsgData_t D = sample(true, true, false, false);
      CHECK(paramsBytes(BIGEND, D.inlineQos).size() == paramsSize(D.inlineQos));
      CHECK(bodyOf(D).size() == 12 + paramsSize(D.inlineQos) + 4); }

    // endian_flag_set: flag 0 set → the body is BIGEND (octetsToInlineQos = 16 reads 00 10).
    { B b = bodyOf(sample(true, false, false, false)); CHECK(b[2] == 0x00 && b[3] == 0x10); }
    // endian_flag_clear: flag 0 clear → the body is LITTLEEND (10 00).
    { B b = bodyOf(sample(false, false, false, false)); CHECK(b[2] == 0x10 && b[3] == 0x00); }
    // body_starts: the body starts with the extra flags (zero ushort) then octetsToInlineQos.
    for (const SubmsgData_t& D : all) { B b = bodyOf(D); Endianness_t e = bodyEndian(D);
      CHECK(B(b.begin(), b.begin() + 4) == cat(u16(e, 0), u16(e, RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG))); }
    // extra_flags_zero: the zero ushort is 00 00 in either order.
    for (const SubmsgData_t& D : all) { B b = bodyOf(D); CHECK(b[0] == 0 && b[1] == 0); }
    // ids_at_offset_4: readerId at offset 4, writerId at offset 8.
    for (const SubmsgData_t& D : all) { B b = bodyOf(D);
      CHECK(B(b.begin() + 4, b.begin() + 8) == ids(D.readerId)); CHECK(B(b.begin() + 8, b.begin() + 12) == ids(D.writerId)); }
    // fixedPart_length: these first fields are 12 octets.
    for (const SubmsgData_t& D : all) { B b = bodyOf(D); CHECK(fixedPart(D).size() == 12 && B(b.begin(), b.begin() + 12) == fixedPart(D)); }

    // no_qos_when_flag_clear: flag 1 clear → no QoS octets (and no payload here → body is 12 octets).
    for (bool f0 : tf) CHECK(bodyOf(sample(f0, false, false, false)).size() == 12);
    // qos_when_flag_set: flag 1 set → every parameter, in order, right after the fixed part.
    for (bool f0 : tf) { SubmsgData_t D = sample(f0, true, false, false); B b = bodyOf(D); B pb = paramsBytes(bodyEndian(D), D.inlineQos);
      CHECK(B(b.begin() + 12, b.begin() + 12 + pb.size()) == pb); }
    // qos_ends_with_sentinel: the list is closed by PID_SENTINEL and a zero ushort.
    for (bool f0 : tf) { SubmsgData_t D = sample(f0, true, false, false); B b = bodyOf(D); Endianness_t e = bodyEndian(D);
      CHECK(B(b.end() - 4, b.end()) == cat(u16(e, PID_SENTINEL), u16(e, 0))); }
    // ... and with no parameters the QoS part is just the sentinel and the zero ushort.
    { SubmsgData_t D = sample(true, true, false, false); D.inlineQos.clear(); CHECK(bodyOf(D).size() == 16); }

    // no_payload: neither flag 2 nor flag 3 → no payload octets.
    for (bool f0 : tf) for (bool f1 : tf) { SubmsgData_t D = sample(f0, f1, false, false); CHECK(bodyOf(D) == cat(fixedPart(D), qosPart(D))); }
    // payload_default_endian: with flag 2 or 3 and the body in DEFAULT_ENDIAN, the payload as is.
    for (bool f2 : tf) for (bool f3 : tf) if (f2 || f3) {
        SubmsgData_t D = sample(DEFAULT_ENDIAN == BIGEND, false, f2, f3); B b = bodyOf(D);
        CHECK(B(b.begin() + 12, b.end()) == D.serializedPayload); }
    // payload_reversed: ... and reversed when the body is not DEFAULT_ENDIAN.
    for (bool f2 : tf) for (bool f3 : tf) if (f2 || f3) {
        SubmsgData_t D = sample(DEFAULT_ENDIAN != BIGEND, false, f2, f3); B b = bodyOf(D);
        B r(D.serializedPayload.rbegin(), D.serializedPayload.rend()); CHECK(B(b.begin() + 12, b.end()) == r); }
    // payloadPart_length: payload length with flag 2 or 3, zero otherwise.
    for (const SubmsgData_t& D : all) { const bool* f = D.SubmessageHeader.flags;
      CHECK(payloadPart(D).size() == ((f[2] || f[3]) ? D.serializedPayload.size() : 0));
      B b = bodyOf(D); CHECK(B(b.end() - payloadPart(D).size(), b.end()) == payloadPart(D)); }

    // dataBody_length: 12 + (params + 4 with flag 1) + (payload with flag 2/3); the whole body matches the model.
    for (const SubmsgData_t& D : all) { const bool* f = D.SubmessageHeader.flags;
      size_t n = 12 + (f[1] ? paramsSize(D.inlineQos) + 4 : 0) + ((f[2] || f[3]) ? D.serializedPayload.size() : 0);
      CHECK(bodyOf(D).size() == n); CHECK(bodyOf(D) == dataBody(D)); }
    // dataBody_minimal: with flags 1, 2, 3 clear, the body is exactly the 12-octet fixed part.
    for (bool f0 : tf) { SubmsgData_t D = sample(f0, false, false, false); CHECK(bodyOf(D) == fixedPart(D)); }
    // body_ignores_writerSN: writerSN is not written.
    for (const SubmsgData_t& D0 : all) { SubmsgData_t D = D0; D.writerSN.high = -7; D.writerSN.low = 0xFFFFFFFFu; CHECK(bodyOf(D) == bodyOf(D0)); }
    // body_ignores_bool_fields: the bool fields are not consulted, nor written into the header flags.
    for (const SubmsgData_t& D0 : all) for (int m = 0; m < 16; ++m) { SubmsgData_t D = D0;
      D.endiannessFlag = m & 1; D.inlineQosFlag = m & 2; D.dataFlag = m & 4; D.keyFlag = m & 8;
      CHECK(createSub(B(), D) == createSub(B(), D0)); }

    // createSubmessageData_layout: submessage header with the body length, then the body.
    for (const SubmsgData_t& D : all) { B body = dataBody(D);
      CHECK(createSub(B(), D) == cat(subHdrBytes(D.SubmessageHeader, body.size()), body)); }
    // createSubmessageData_prefix: the output's existing octets are kept, the submessage is appended.
    { const B pre{0xDE, 0xAD, 0xBE, 0xEF, 0x01}; for (const SubmsgData_t& D : all) { B s = createSub(pre, D);
      CHECK(B(s.begin(), s.begin() + pre.size()) == pre); CHECK(B(s.begin() + pre.size(), s.end()) == createSub(B(), D)); } }
    // createSubmessageData_ok: the result is true.
    for (const SubmsgData_t& D : all) { bool ok = false; createSub(B(), D, &ok); CHECK(ok); }

    // --- createMessageData ---
    GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x30 + i);
    auto message = [&](SubmsgData_t D, bool* ok) {
        CDRMessage_t m; C::initCDRMsg(&m); *ok = C::createMessageData(&m, gp, &D); return bytes(m);
    };
    // createMessageData_layout: RTPS header with the given prefix, then the DATA submessage.
    { const B rtps = cat(B{'R', 'T', 'P', 'S', 2, 1, 0, 0}, B(gp.value.begin(), gp.value.end()));
      CHECK(hdrBytes(gp) == rtps);
      for (const SubmsgData_t& D : all) { bool ok = false; CHECK(message(D, &ok) == cat(hdrBytes(gp), createSub(B(), D))); } }
    // createMessageData_ok: the result is true.
    for (const SubmsgData_t& D : all) { bool ok = false; message(D, &ok); CHECK(ok); }
    DONE();
}

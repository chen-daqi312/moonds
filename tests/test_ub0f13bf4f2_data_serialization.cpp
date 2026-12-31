// Unit ub0f13bf4f2 -- DataSubmessageSerialization.lean (60 theorems): createSubmessageData and
// createMessageData, one block per Source-semantics sentence.
#include <algorithm>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static SubmsgData_t mk(bool f0, bool f1, bool f2, bool f3, const B& payload = {}, const std::vector<Parameter_t>& qos = {}) {
    SubmsgData_t d; bool f[4] = {f0, f1, f2, f3}; for (int i = 0; i < 4; ++i) d.SubmessageHeader.flags[i] = f[i];
    d.readerId = EntityId_t(1, 2, 3, 7); d.writerId = EntityId_t(4, 5, 6, 2); d.serializedPayload = payload; d.inlineQos = qos; return d;
}
static B sub(SubmsgData_t d) { CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_MAX_SIZE); C::createSubmessageData(&m, &d); return B(m.buffer.begin(), m.buffer.end()); }
static B body(SubmsgData_t d) { B s = sub(d); return B(s.begin() + 4, s.end()); }
static Parameter_t par(uint16_t pid, B v) { Parameter_t p; p.pid = pid; p.value = v; return p; }
int main() {
    const bool bigDefault = DEFAULT_ENDIAN == BIGEND;
    // endian_flag_set / endian_flag_clear: flag 0 set -> BIGEND body, clear -> LITTLEEND body
    { B b1 = body(mk(true, false, false, false)), b0 = body(mk(false, false, false, false));
      CHECK(b1[2] == 0 && b1[3] == 16); CHECK(b0[2] == 16 && b0[3] == 0); }
    // body_starts / extra_flags_zero: a zero ushort, then octetsToInlineQos
    { for (bool f0 : {true, false}) { B b = body(mk(f0, false, false, false)); CHECK(b[0] == 0 && b[1] == 0); } }
    // ids_at_offset_4: readerId then writerId at 4 and 8
    { B b = body(mk(true, false, false, false)); CHECK((B(b.begin() + 4, b.begin() + 8) == B{1, 2, 3, 7}));
      CHECK((B(b.begin() + 8, b.begin() + 12) == B{4, 5, 6, 2})); }
    // fixedPart_length / dataBody_minimal: 12 bytes with no QoS and no payload
    CHECK(body(mk(true, false, false, false)).size() == 12);
    // no_qos_when_flag_clear
    CHECK(body(mk(true, false, false, false, {}, {par(0x0F, {1, 2})})).size() == 12);
    // qos_when_flag_set: every parameter in order, then the closing sentinel
    { B b = body(mk(true, true, false, false, {}, {par(0x0F, {0xAA, 0xBB}), par(0x10, {0xCC})}));
      CHECK((B(b.begin() + 12, b.end() - 4) == B{0, 0x0F, 0, 2, 0xAA, 0xBB, 0, 0x10, 0, 1, 0xCC})); }
    // qos_ends_with_sentinel: PID_SENTINEL then a zero ushort; also with an empty list
    { B b = body(mk(true, true, false, false)); CHECK(b.size() == 16); CHECK((B(b.end() - 4, b.end()) == B{0, 1, 0, 0}));
      B l = body(mk(false, true, false, false)); CHECK((B(l.end() - 4, l.end()) == B{1, 0, 0, 0})); }
    // no_payload: neither flag 2 nor flag 3
    CHECK(body(mk(true, false, false, false, {1, 2, 3})).size() == 12);
    // payload_default_endian / payload_reversed / payloadPart_length: flag 2 or flag 3 write it
    { B pl = {1, 2, 3}, rev = {3, 2, 1};
      for (bool f2 : {true, false}) {
          bool f3 = !f2;
          B same = body(mk(bigDefault, false, f2, f3, pl)), opp = body(mk(!bigDefault, false, f2, f3, pl));
          CHECK(same.size() == 15 && opp.size() == 15);
          CHECK((B(same.end() - 3, same.end()) == pl)); CHECK((B(opp.end() - 3, opp.end()) == rev)); } }
    // dataBody_length: 12, plus parameters and 4 with InlineQoS, plus the payload with Data/Key
    { B pl(5, 9); auto q = std::vector<Parameter_t>{par(1, {1, 2, 3}), par(2, {})};
      CHECK(body(mk(true, true, true, false, pl, q)).size() == 12 + (4 + 3 + 4) + 4 + 5); }
    // body_ignores_writerSN
    { SubmsgData_t a = mk(true, true, true, false, {1}), b = a; b.writerSN.high = 5; b.writerSN.low = 99; CHECK(sub(a) == sub(b)); }
    // body_ignores_bool_fields: only the header flags decide the layout
    { SubmsgData_t a = mk(true, false, false, false), b = a;
      b.endiannessFlag = false; b.inlineQosFlag = true; b.dataFlag = true; b.keyFlag = true; CHECK(sub(a) == sub(b)); }
    // createSubmessageData_layout: header with the body length, then the body
    { SubmsgData_t d = mk(true, true, true, false, {9, 8}, {par(3, {1})}); B s = sub(d), b = body(d);
      CHECK(s.size() == 4 + b.size()); CHECK(s[0] == SUBMSG_DATA); CHECK(s[1] == d.SubmessageHeader.flagsOctet());
      CHECK(s[2] * 256 + s[3] == (int)b.size() || s[3] * 256 + s[2] == (int)b.size()); }
    // createSubmessageData_prefix: the output keeps what it already holds
    { CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_MAX_SIZE); C::addOctet(&m, 0x42); SubmsgData_t d = mk(true, false, false, false);
      CHECK(C::createSubmessageData(&m, &d)); CHECK(m.buffer[0] == 0x42); CHECK(m.w_pos == 1 + 16); }
    // createSubmessageData_ok
    { CDRMessage_t m; SubmsgData_t d = mk(false, true, true, true, {1}); CHECK(C::createSubmessageData(&m, &d)); }
    // createMessageData_layout / createMessageData_ok: 20-byte header with the prefix, then the submessage
    { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = (octet)(0xA0 + i);
      SubmsgData_t d = mk(true, true, true, false, {7, 7}, {par(0x0F, {1})}); CDRMessage_t out;
      CHECK(C::createMessageData(&out, g, &d)); B all(out.buffer.begin(), out.buffer.end()), s = sub(d);
      CHECK(all.size() == 20 + s.size()); CHECK((B(all.begin(), all.begin() + 4) == B{'R', 'T', 'P', 'S'}));
      CHECK((B(all.begin() + 8, all.begin() + 20) == B(g.value.begin(), g.value.end()))); CHECK((B(all.begin() + 20, all.end()) == s)); }
    DONE();
}

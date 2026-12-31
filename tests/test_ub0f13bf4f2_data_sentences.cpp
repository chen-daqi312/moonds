// Unit ub0f13bf4f2 -- DataSubmessageSerialization.lean: one block per sentence theorem
// (sentence_summary_1..2, sentence_semantics_1..18, sentence_statement_1..16).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static SubmsgData_t mk(bool f0, bool f1, bool f2, bool f3, const B& pl = {}, const std::vector<Parameter_t>& q = {}) {
    SubmsgData_t d; bool f[4] = {f0, f1, f2, f3}; for (int i = 0; i < 4; ++i) d.SubmessageHeader.flags[i] = f[i];
    d.readerId = EntityId_t(1, 2, 3, 7); d.writerId = EntityId_t(4, 5, 6, 2); d.serializedPayload = pl; d.inlineQos = q; return d;
}
static B sub(SubmsgData_t d) { CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_MAX_SIZE); C::createSubmessageData(&m, &d); return B(m.buffer.begin(), m.buffer.end()); }
static B body(SubmsgData_t d) { B s = sub(d); return B(s.begin() + 4, s.end()); }
static Parameter_t par(uint16_t pid, B v) { Parameter_t p; p.pid = pid; p.value = v; return p; }
static B slice(const B& b, size_t i, size_t j) { return B(b.begin() + i, b.begin() + j); }
static bool endianOk(bool f0) { B b = body(mk(f0, false, false, false)); return f0 ? (b[2] == 0 && b[3] == 16) : (b[2] == 16 && b[3] == 0); }
static bool bodyStarts() { for (bool f : {true, false}) { B b = body(mk(f, false, false, false)); if (b[0] != 0 || b[1] != 0) return false; } return true; }
static bool idsOk() { B b = body(mk(true, false, false, false)); return slice(b, 4, 8) == B{1, 2, 3, 7} && slice(b, 8, 12) == B{4, 5, 6, 2}; }
static bool fixed12() { return body(mk(true, false, false, false)).size() == 12; }
static bool noQos() { return body(mk(true, false, false, false, {}, {par(0x0F, {1, 2})})).size() == 12; }
static bool qosSet() { B b = body(mk(true, true, false, false, {}, {par(0x0F, {0xAA, 0xBB}), par(0x10, {0xCC})}));
    return slice(b, 12, b.size() - 4) == B{0, 0x0F, 0, 2, 0xAA, 0xBB, 0, 0x10, 0, 1, 0xCC}; }
static bool sentinel() { B b = body(mk(true, true, false, false)); return b.size() == 16 && slice(b, 12, 16) == B{0, 1, 0, 0}; }
static bool noPayload() { return body(mk(true, false, false, false, {1, 2, 3})).size() == 12; }
static bool payloadDefault() { bool big = DEFAULT_ENDIAN == BIGEND; B b = body(mk(big, false, true, false, {1, 2, 3})); return b.size() == 15 && slice(b, 12, 15) == B{1, 2, 3}; }
static bool payloadRev() { bool big = DEFAULT_ENDIAN == BIGEND; B b = body(mk(!big, false, false, true, {1, 2, 3})); return b.size() == 15 && slice(b, 12, 15) == B{3, 2, 1}; }
static bool lengthOk() { B pl(5, 9); return body(mk(true, true, true, false, pl, {par(1, {1, 2, 3}), par(2, {})})).size() == 12 + (4 + 3 + 4) + 4 + 5; }
static bool ignoresSN() { SubmsgData_t a = mk(true, true, true, false, {1}), b = a; b.writerSN.high = 5; b.writerSN.low = 99; return sub(a) == sub(b); }
static bool ignoresBools() { SubmsgData_t a = mk(true, false, false, false), b = a; b.endiannessFlag = false; b.inlineQosFlag = true; b.dataFlag = true; b.keyFlag = true; return sub(a) == sub(b); }
static bool subLayout() { SubmsgData_t d = mk(true, true, true, false, {9, 8}, {par(3, {1})}); B s = sub(d), b = body(d);
    return s.size() == 4 + b.size() && s[0] == SUBMSG_DATA && s[1] == d.SubmessageHeader.flagsOctet() && (s[2] * 256 + s[3] == (int)b.size() || s[3] * 256 + s[2] == (int)b.size()); }
static bool subPrefix() { CDRMessage_t m; C::initCDRMsg(&m, RTPSMESSAGE_MAX_SIZE); C::addOctet(&m, 0x42); SubmsgData_t d = mk(true, false, false, false);
    return C::createSubmessageData(&m, &d) && m.buffer[0] == 0x42 && m.w_pos == 1 + 16; }
static bool subOk() { CDRMessage_t m; SubmsgData_t d = mk(false, true, true, true, {1}); return C::createSubmessageData(&m, &d); }
static GuidPrefix_t gp() { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = (octet)(0xA0 + i); return g; }
static bool msgLayout() { GuidPrefix_t g = gp(); SubmsgData_t d = mk(true, true, true, false, {7, 7}, {par(0x0F, {1})}); CDRMessage_t out;
    if (!C::createMessageData(&out, g, &d)) return false; B all(out.buffer.begin(), out.buffer.end());
    return all.size() == 20 + sub(d).size() && slice(all, 0, 4) == B{'R', 'T', 'P', 'S'} && slice(all, 8, 20) == B(g.value.begin(), g.value.end()) && slice(all, 20, all.size()) == sub(d); }
static bool msgOk() { GuidPrefix_t g = gp(); SubmsgData_t d = mk(false, false, false, false); CDRMessage_t out; return C::createMessageData(&out, g, &d); }
int main() {
    // sentence_summary_1: body_starts, ids_at_offset_4, qos_ends_with_sentinel, payloadPart_length, createSubmessageData_layout
    CHECK(bodyStarts()); CHECK(idsOk()); CHECK(sentinel()); CHECK(payloadDefault()); CHECK(subLayout());
    // sentence_summary_2: createMessageData_layout
    CHECK(msgLayout());
    // sentence_semantics_1 .. 18
    CHECK(endianOk(true));                    // 1 endian_flag_set
    CHECK(endianOk(false));                   // 2 endian_flag_clear
    CHECK(bodyStarts());                      // 3 body_starts, extra_flags_zero
    CHECK(idsOk());                           // 4 ids_at_offset_4
    CHECK(fixed12());                         // 5 fixedPart_length
    CHECK(noQos());                           // 6 no_qos_when_flag_clear
    CHECK(qosSet());                          // 7 qos_when_flag_set
    CHECK(sentinel());                        // 8 qos_ends_with_sentinel
    CHECK(noPayload());                       // 9 no_payload
    CHECK(payloadDefault());                  // 10 payload_default_endian
    CHECK(payloadRev());                      // 11 payload_reversed, payloadPart_length
    CHECK(lengthOk()); CHECK(fixed12());      // 12 dataBody_length, dataBody_minimal
    CHECK(ignoresSN());                       // 13 body_ignores_writerSN
    CHECK(ignoresBools());                    // 14 body_ignores_bool_fields
    CHECK(subLayout()); CHECK(subPrefix());   // 15 createSubmessageData_layout, _prefix
    CHECK(subOk());                           // 16 createSubmessageData_ok
    CHECK(msgLayout());                       // 17 createMessageData_layout
    CHECK(msgOk());                           // 18 createMessageData_ok
    // sentence_statement_1 .. 16
    CHECK(msgLayout());                       // 1 header gets the GUID prefix, written first
    CHECK(msgLayout());                       // 2 DATA submessage appended after the header
    CHECK(msgOk());                           // 3 result is true
    CHECK(bodyStarts());                      // 4 fresh buffer holds the body
    CHECK(endianOk(true) && endianOk(false)); // 5 byte order from flag 0
    CHECK(bodyStarts());                      // 6 zero ushort extra flags
    CHECK(bodyStarts());                      // 7 octetsToInlineQos
    CHECK(idsOk());                           // 8 readerId then writerId
    CHECK(qosSet() && noQos());               // 9 inline QoS iff flag 1
    CHECK(sentinel());                        // 10 PID_SENTINEL + zero ushort
    CHECK(noPayload() && payloadDefault());   // 11 payload iff flag 2 or 3
    CHECK(payloadDefault());                  // 12 as is in DEFAULT_ENDIAN
    CHECK(payloadRev());                      // 13 reversed otherwise
    CHECK(subLayout() && lengthOk());         // 14 header carries the body's w_pos
    CHECK(subPrefix());                       // 15 body appended to the output
    CHECK(subOk());                           // 16 result is true
    DONE();
}

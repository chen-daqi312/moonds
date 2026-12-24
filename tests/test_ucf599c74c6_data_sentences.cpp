// Unit ucf599c74c6: one block per theory sentence of DataSubmessageSerialization.
// Each block is tagged with the sentence it checks and the Lean theorem(s) that sentence names.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B slice(const B& b, size_t from, size_t n) { return B(b.begin() + from, b.begin() + from + n); }
static B tail(const B& b, size_t from) { return B(b.begin() + from, b.end()); }

// A DATA record with header flags 0..3 as given; ids, one parameter, a 3-byte payload.
static SubmsgData_t data(bool f0, bool f1, bool f2, bool f3) {
    SubmsgData_t d;
    d.SubmessageHeader.flags[0] = f0; d.SubmessageHeader.flags[1] = f1;
    d.SubmessageHeader.flags[2] = f2; d.SubmessageHeader.flags[3] = f3;
    d.readerId = EntityId_t(0, 0, 1, 0x04); d.writerId = EntityId_t(0, 0, 1, 0x03);
    d.writerSN = {0, 42};
    Parameter_t p; p.pid = 0x0015; p.value = {9, 8}; d.inlineQos.push_back(p);
    d.serializedPayload = {0xA1, 0xB2, 0xC3};
    return d;
}
// The submessage alone (4-byte submessage header + body) and its body.
static B sub(SubmsgData_t d) { CDRMessage_t m; C::createSubmessageData(&m, &d); return bytes(m); }
static B body(const SubmsgData_t& d) { return tail(sub(d), 4); }
// Flag 0 value that makes the body DEFAULT_ENDIAN (set → BIGEND, clear → LITTLEEND).
static const bool F0_DEFAULT = (DEFAULT_ENDIAN == BIGEND);

int main() {
    const B READER{0, 0, 1, 0x04}, WRITER{0, 0, 1, 0x03};

    // [Data] Header flag 0 set → the body is BIGEND.  → endian_flag_set
    { B b = body(data(true, false, false, false)); CHECK((slice(b, 2, 2) == B{0x00, 0x10})); }
    // [Data] Header flag 0 clear → the body is LITTLEEND.  → endian_flag_clear
    { B b = body(data(false, false, false, false)); CHECK((slice(b, 2, 2) == B{0x10, 0x00})); }
    // [Data] The body starts with the extra flags (a zero ushort) and octetsToInlineQos.  → body_starts, extra_flags_zero
    { for (bool f0 : {true, false}) { B b = body(data(f0, false, false, false));
        CHECK((slice(b, 0, 2) == B{0, 0}));
        CHECK(b[2] + 256u * b[3] == RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG ||
              b[3] + 256u * b[2] == RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG); } }
    // [Data] readerId then writerId follow at offsets 4 and 8.  → ids_at_offset_4
    { B b = body(data(true, false, false, false)); CHECK(slice(b, 4, 4) == READER); CHECK(slice(b, 8, 4) == WRITER); }
    // [Data] These first fields take 12 bytes.  → fixedPart_length
    { CHECK(body(data(true, false, false, false)).size() == 12); CHECK(body(data(false, false, false, false)).size() == 12); }
    // [Data] With flag 1 (InlineQoS) clear, no QoS bytes are written.  → no_qos_when_flag_clear
    { SubmsgData_t d = data(true, false, false, false); d.inlineQos.resize(5); CHECK(body(d).size() == 12); }
    // [Data] With flag 1 set, every inline QoS parameter is written in order.  → qos_when_flag_set
    { SubmsgData_t d = data(true, true, false, false); Parameter_t q; q.pid = 0x0070; q.value = {1, 2, 3, 4}; d.inlineQos.push_back(q);
      B b = body(d); CHECK((slice(b, 12, 6) == B{0x00, 0x15, 0x00, 0x02, 9, 8}));
      CHECK((slice(b, 18, 8) == B{0x00, 0x70, 0x00, 0x04, 1, 2, 3, 4})); }
    // [Data] The QoS list is closed by PID_SENTINEL and a zero ushort.  → qos_ends_with_sentinel
    { B be = body(data(true, true, false, false)), le = body(data(false, true, false, false));
      CHECK((tail(be, be.size() - 4) == B{0x00, 0x01, 0x00, 0x00})); CHECK((tail(le, le.size() - 4) == B{0x01, 0x00, 0x00, 0x00}));
      SubmsgData_t e = data(true, true, false, false); e.inlineQos.clear(); CHECK((tail(body(e), 12) == B{0x00, 0x01, 0x00, 0x00})); }
    // [Data] With neither flag 2 (Data) nor flag 3 (Key), no payload is written.  → no_payload
    { CHECK(body(data(true, false, false, false)).size() == 12); CHECK(body(data(true, true, false, false)).size() == 22); }
    // [Data] Otherwise the payload is written as is when the body is DEFAULT_ENDIAN.  → payload_default_endian
    { for (int k : {2, 3}) { SubmsgData_t d = data(F0_DEFAULT, false, k == 2, k == 3);
        B b = body(d); CHECK((tail(b, 12) == B{0xA1, 0xB2, 0xC3})); } }
    // [Data] … and reversed when it is not.  → payload_reversed, payloadPart_length
    { for (int k : {2, 3}) { SubmsgData_t d = data(!F0_DEFAULT, false, k == 2, k == 3);
        B b = body(d); CHECK((tail(b, 12) == B{0xC3, 0xB2, 0xA1})); CHECK(b.size() - 12 == d.serializedPayload.size()); } }
    // [Data] The body length is 12, plus parameters and 4 with InlineQoS, plus the payload with Data/Key.  → dataBody_length, dataBody_minimal
    { for (int mask = 0; mask < 8; ++mask) { bool q = mask & 1, dt = mask & 2, ky = mask & 4;
        size_t want = 12 + (q ? 6 + 4 : 0) + ((dt || ky) ? 3 : 0);
        CHECK(body(data(true, q, dt, ky)).size() == want); }
      CHECK(body(data(true, false, false, false)).size() == 12); }
    // [Data] writerSN is not written by this version.  → body_ignores_writerSN
    { SubmsgData_t a = data(true, true, true, false), b = a; b.writerSN = {0x7FFFFFFF, 0xFFFFFFFFu}; CHECK(body(a) == body(b)); }
    // [Data] The boolean fields are not consulted; only the header flags decide the layout.  → body_ignores_bool_fields
    { SubmsgData_t a = data(true, false, true, false), b = a;
      b.endiannessFlag = !a.endiannessFlag; b.inlineQosFlag = true; b.dataFlag = false; b.keyFlag = true;
      CHECK(sub(a) == sub(b)); }
    // [Data] The submessage header is written with the body length, then the body, appended to the output.  → createSubmessageData_layout, createSubmessageData_prefix
    { SubmsgData_t d = data(true, true, true, false); B s = sub(d); B b = tail(s, 4);
      CHECK(s[0] == DATA); CHECK(s[1] == d.SubmessageHeader.flagsOctet()); CHECK(s[2] * 256u + s[3] == b.size()); }
    // [Data] createSubmessageData returns true.  → createSubmessageData_ok
    { for (int mask = 0; mask < 16; ++mask) { SubmsgData_t d = data(mask & 1, mask & 2, mask & 4, mask & 8); CDRMessage_t m;
        CHECK(C::createSubmessageData(&m, &d)); } }
    // [Data] createMessageData writes the RTPS header with the given GUID prefix, then the DATA submessage.  → createMessageData_layout
    { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = static_cast<octet>(0x30 + i);
      SubmsgData_t d = data(true, true, true, false); CDRMessage_t m; C::createMessageData(&m, g, &d); B all = bytes(m);
      CHECK((slice(all, 0, 4) == B{'R', 'T', 'P', 'S'})); CHECK(slice(all, 8, 12) == B(g.value.begin(), g.value.end()));
      CHECK(tail(all, 20) == sub(data(true, true, true, false))); }
    // [Data] createMessageData returns true.  → createMessageData_ok
    { GuidPrefix_t g; SubmsgData_t d = data(false, false, true, false); CDRMessage_t m; CHECK(C::createMessageData(&m, g, &d)); }

    // ---- Statement coverage of DataSubMessage.hpp ----
    // [Data] createMessageData: a default RTPS header gets the given GUID prefix and is written first.  → createMessageData_layout
    { GuidPrefix_t g; g.value.fill(0x5A); SubmsgData_t d = data(true, false, false, false); CDRMessage_t m, h0;
      C::createMessageData(&m, g, &d); Header_t h; h.guidPrefix = g; C::createHeader(&h0, &h); CHECK(slice(bytes(m), 0, 20) == bytes(h0)); }
    // [Data] createMessageData: the DATA submessage is built in a fresh buffer and appended after the header.  → createMessageData_layout
    { GuidPrefix_t g; CDRMessage_t m; C::addOctet(&m, 0xEE); SubmsgData_t d = data(false, true, true, true);
      C::createMessageData(&m, g, &d); B all = bytes(m); CHECK(all[0] == 0xEE); CHECK(tail(all, 21) == sub(data(false, true, true, true))); }
    // [Data] createMessageData: no step fails, so the result is true.  → createMessageData_ok
    { GuidPrefix_t g; SubmsgData_t d = data(true, true, true, true); CDRMessage_t m; CHECK(C::createMessageData(&m, g, &d)); }
    // [Data] createSubmessageData: a fresh, empty buffer holds the body.  → body_starts
    { CDRMessage_t m; m.msg_endian = LITTLEEND; SubmsgData_t d = data(true, false, false, false); C::createSubmessageData(&m, &d);
      CHECK((slice(bytes(m), 4, 4) == B{0, 0, 0x00, 0x10})); }  // output's own order does not leak into the body
    // [Data] createSubmessageData: the body's byte order comes from header flag 0.  → endian_flag_set, endian_flag_clear
    { CHECK(body(data(true, false, false, false))[3] == 0x10); CHECK(body(data(false, false, false, false))[2] == 0x10); }
    // [Data] createSubmessageData: a zero ushort (extra flags) is written.  → extra_flags_zero, body_starts
    { CHECK((slice(body(data(false, true, true, true)), 0, 2) == B{0, 0})); }
    // [Data] createSubmessageData: octetsToInlineQos is written.  → body_starts
    { B b = body(data(true, false, false, false)); CHECK(b[2] * 256u + b[3] == RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG); }
    // [Data] createSubmessageData: readerId then writerId are written.  → ids_at_offset_4
    { B b = body(data(false, true, true, false)); CHECK(slice(b, 4, 4) == READER && slice(b, 8, 4) == WRITER); }
    // [Data] createSubmessageData: if flag 1 is set, each inline QoS parameter is written.  → qos_when_flag_set, no_qos_when_flag_clear
    { CHECK(body(data(true, true, false, false)).size() == 22); CHECK(body(data(true, false, false, false)).size() == 12); }
    // [Data] createSubmessageData: PID_SENTINEL and a zero ushort close the list.  → qos_ends_with_sentinel
    { B b = body(data(true, true, true, false)); CHECK((slice(b, 18, 4) == B{0x00, 0x01, 0x00, 0x00})); }
    // [Data] createSubmessageData: if flag 2 or flag 3 is set, the payload is written.  → no_payload, payloadPart_length
    { CHECK(body(data(true, false, true, false)).size() == 15); CHECK(body(data(true, false, false, true)).size() == 15);
      CHECK(body(data(true, false, true, true)).size() == 15); }
    // [Data] createSubmessageData: as is in DEFAULT_ENDIAN.  → payload_default_endian
    { CHECK((tail(body(data(F0_DEFAULT, false, true, false)), 12) == B{0xA1, 0xB2, 0xC3})); }
    // [Data] createSubmessageData: reversed otherwise.  → payload_reversed
    { CHECK((tail(body(data(!F0_DEFAULT, false, true, false)), 12) == B{0xC3, 0xB2, 0xA1})); }
    // [Data] createSubmessageData: the submessage header is written with the body's w_pos as length.  → createSubmessageData_layout, dataBody_length
    { B be = sub(data(true, true, true, false)), le = sub(data(false, true, true, false));
      CHECK(be[2] * 256u + be[3] == be.size() - 4); CHECK(le[2] * 256u + le[3] == le.size() - 4); }  // output order, not flag 0
    // [Data] createSubmessageData: the body is appended to the output message.  → createSubmessageData_prefix
    { CDRMessage_t m; C::addULong(&m, 0xDEADBEEFu); SubmsgData_t d = data(true, false, true, false); C::createSubmessageData(&m, &d);
      B all = bytes(m); CHECK((slice(all, 0, 4) == B{0xDE, 0xAD, 0xBE, 0xEF})); CHECK(tail(all, 4) == sub(data(true, false, true, false))); }
    // [Data] createSubmessageData: the result is true.  → createSubmessageData_ok
    { SubmsgData_t d = data(false, false, false, false); CDRMessage_t m; CHECK(C::createSubmessageData(&m, &d)); }

    DONE();
}


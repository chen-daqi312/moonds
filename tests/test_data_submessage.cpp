// One check per DataSubmessageSerialization theory statement.
#include <algorithm>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B sub(const B& b, size_t from, size_t n) { return B(b.begin() + from, b.begin() + from + n); }

static SubmsgData_t sample(bool f0, bool qos, bool data, bool key) {
    SubmsgData_t d;
    d.SubmessageHeader.flags[0] = f0; d.SubmessageHeader.flags[1] = qos;
    d.SubmessageHeader.flags[2] = data; d.SubmessageHeader.flags[3] = key;
    // bool fields deliberately disagree with the header flags: they must be ignored
    d.endiannessFlag = !f0; d.inlineQosFlag = !qos; d.dataFlag = !data; d.keyFlag = !key;
    d.readerId = EntityId_t(1, 2, 3, 4); d.writerId = EntityId_t(5, 6, 7, 8);
    d.writerSN = {0x11, 0x22};
    d.inlineQos = {Parameter_t{0x0070, {0xA, 0xB, 0xC, 0xD}}, Parameter_t{0x0071, {0xE, 0xF, 0x10, 0x11}}};
    d.serializedPayload = {0x00, 0x01, 0x00, 0x00, 'h', 'i', 0, 0};
    return d;
}

int main() {
    for (int f0 = 0; f0 < 2; ++f0) for (int q = 0; q < 2; ++q) for (int dk = 0; dk < 4; ++dk) {
        const bool data = dk & 1, key = dk & 2;
        SubmsgData_t d = sample(f0, q, data, key);
        CDRMessage_t m;
        CHECK(C::createSubmessageData(&m, &d));                           // returns true
        B out = bytes(m);
        B body(out.begin() + 4, out.end());
        const bool big = f0;                                               // flag 0 set → BIGEND
        auto u16 = [big](uint16_t v) { return big ? B{octet(v >> 8), octet(v)} : B{octet(v), octet(v >> 8)}; };
        // header: kind, flags as given, body length in the output message's order
        CHECK(out[0] == DATA);
        CHECK(out[1] == d.SubmessageHeader.flagsOctet());
        CHECK(sub(out, 2, 2) == (B{octet(body.size() >> 8), octet(body.size())}));  // CdrMessageWriter: length in the output's order (BIGEND)
        // fixed part: extra flags zero, octetsToInlineQos, readerId at 4, writerId at 8
        CHECK((sub(body, 0, 2) == B{0, 0}));
        CHECK(sub(body, 2, 2) == u16(RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG));
        CHECK((sub(body, 4, 8) == B{1, 2, 3, 4, 5, 6, 7, 8}));
        size_t pos = 12;
        if (q) {                                                           // each parameter, in order
            for (const auto& p : d.inlineQos) {
                CHECK(sub(body, pos, 2) == u16(p.pid));
                CHECK(sub(body, pos + 2, 2) == u16(static_cast<uint16_t>(p.value.size())));
                CHECK(sub(body, pos + 4, p.value.size()) == p.value);
                pos += 4 + p.value.size();
            }
            CHECK(sub(body, pos, 2) == u16(PID_SENTINEL));                 // PID_SENTINEL, zero
            CHECK((sub(body, pos + 2, 2) == B{0, 0}));
            pos += 4;
        }
        if (data || key) {                                                 // payload, as is or reversed
            B p = d.serializedPayload;
            if ((big ? BIGEND : LITTLEEND) != DEFAULT_ENDIAN) std::reverse(p.begin(), p.end());
            CHECK(sub(body, pos, p.size()) == p);
            pos += p.size();
        }
        CHECK(body.size() == pos);                                         // 12 [+ params+4] [+ payload]
        // writerSN (0x11/0x22) never appears after the ids unless inside QoS/payload
        if (!q && !data && !key) CHECK(body.size() == 12);
    }
    // Appended to whatever the output already holds.
    {
        SubmsgData_t d = sample(true, false, true, false);
        CDRMessage_t m; C::addOctet(&m, 0x99);
        C::createSubmessageData(&m, &d);
        CHECK(m.buffer[0] == 0x99 && m.buffer[1] == DATA);
    }
    // createMessageData: RTPS header with the GUID prefix, then the submessage.
    {
        SubmsgData_t d = sample(true, true, true, false), d2 = d;
        GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x40 + i);
        CDRMessage_t m;
        CHECK(C::createMessageData(&m, gp, &d));
        B out = bytes(m);
        CHECK((sub(out, 0, 4) == B{'R', 'T', 'P', 'S'}));
        CHECK(B(gp.value.begin(), gp.value.end()) == sub(out, 8, 12));
        CDRMessage_t s; C::createSubmessageData(&s, &d2);
        CHECK(B(out.begin() + 20, out.end()) == bytes(s));
    }
    DONE();
}

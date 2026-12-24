// Unit u84ba2789bf — DataSubmessageSerialization, one check per sentence of the theory.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;

static B body(const CDRMessage_t& m) { return B(m.buffer.begin() + 4, m.buffer.begin() + m.w_pos); }
static uint16_t u16(const B& b, size_t i, bool big) { return big ? uint16_t(b[i] << 8 | b[i + 1]) : uint16_t(b[i + 1] << 8 | b[i]); }

static SubmsgData_t sample(bool big, bool qos, bool data, bool key) {
    SubmsgData_t d;
    d.SubmessageHeader.flags[0] = big; d.SubmessageHeader.flags[1] = qos;
    d.SubmessageHeader.flags[2] = data; d.SubmessageHeader.flags[3] = key;
    d.readerId = EntityId_t(1, 2, 3, 4); d.writerId = EntityId_t(5, 6, 7, 8);
    d.inlineQos = {Parameter_t{0x0070, {9, 9, 9, 9}}};
    d.serializedPayload = {0xA, 0xB, 0xC};
    return d;
}

int main() {
    for (int big = 0; big < 2; ++big) {
        // Flag 0 set → BIGEND body, clear → LITTLEEND; body starts with zero extra flags and octetsToInlineQos.
        CDRMessage_t m; SubmsgData_t d = sample(big, false, false, false);
        CHECK(CDRMessageCreator::createSubmessageData(&m, &d));          // returns true
        B b = body(m);
        CHECK(u16(b, 0, big) == 0);
        CHECK(u16(b, 2, big) == RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG);
        // readerId then writerId at offsets 4 and 8; fixed part is 12 bytes; no QoS, no payload.
        CHECK(B(b.begin() + 4, b.begin() + 8) == B({1, 2, 3, 4}) && B(b.begin() + 8, b.begin() + 12) == B({5, 6, 7, 8}));
        CHECK(b.size() == 12);
        // Submessage header: kind, flags octet, body length (in the output's order); body appended after it.
        CHECK(m.buffer[0] == DATA && m.buffer[1] == d.SubmessageHeader.flagsOctet());
        CHECK(u16(m.buffer, 2, true) == 12 && m.w_pos == 16);  // length in the output's order (BIGEND)

        // Flag 1: every parameter in order, closed by PID_SENTINEL and a zero ushort (12 + params + 4).
        CDRMessage_t q; SubmsgData_t dq = sample(big, true, false, false);
        CDRMessageCreator::createSubmessageData(&q, &dq); B bq = body(q);
        CHECK(bq.size() == 12 + 8 + 4 && u16(bq, 12, big) == 0x0070 && u16(bq, 20, big) == PID_SENTINEL && u16(bq, 22, big) == 0);

        // Flag 2 or 3: payload as is in DEFAULT_ENDIAN, reversed otherwise.
        for (int which = 2; which <= 3; ++which) {
            CDRMessage_t p; SubmsgData_t dp = sample(big, false, which == 2, which == 3);
            CDRMessageCreator::createSubmessageData(&p, &dp); B bp = body(p);
            B tail(bp.begin() + 12, bp.end());
            const bool asIs = (big ? BIGEND : LITTLEEND) == DEFAULT_ENDIAN;
            CHECK(tail == (asIs ? B({0xA, 0xB, 0xC}) : B({0xC, 0xB, 0xA})));
        }
    }
    // writerSN and the boolean fields are not consulted: only the header flags decide the layout.
    {
        CDRMessage_t a, c; SubmsgData_t x = sample(true, true, true, false), y = x;
        y.writerSN.high = 77; y.writerSN.low = 9; y.endiannessFlag = !y.endiannessFlag;
        y.inlineQosFlag = !y.inlineQosFlag; y.dataFlag = !y.dataFlag; y.keyFlag = !y.keyFlag;
        CDRMessageCreator::createSubmessageData(&a, &x); CDRMessageCreator::createSubmessageData(&c, &y);
        CHECK(a.buffer == c.buffer);
    }
    // Output is appended: existing bytes stay as a prefix.
    {
        CDRMessage_t m; CDRMessageCreator::addOctet(&m, 0x42); SubmsgData_t d = sample(true, false, true, false);
        CDRMessageCreator::createSubmessageData(&m, &d);
        CHECK(m.buffer[0] == 0x42 && m.buffer[1] == DATA);
    }
    // createMessageData: the RTPS header with the GUID prefix, then the DATA submessage; returns true.
    {
        GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x10 + i);
        CDRMessage_t full, sub; SubmsgData_t d = sample(false, true, true, false);
        CHECK(CDRMessageCreator::createMessageData(&full, gp, &d));
        CDRMessageCreator::createSubmessageData(&sub, &d);
        CHECK(full.w_pos == 20 + sub.w_pos);
        CHECK(B(full.buffer.begin(), full.buffer.begin() + 4) == B({'R', 'T', 'P', 'S'}));
        CHECK(full.buffer[4] == PROTOCOLVERSION.major && full.buffer[5] == PROTOCOLVERSION.minor);
        CHECK(full.buffer[6] == 0 && full.buffer[7] == 0);
        CHECK(B(full.buffer.begin() + 8, full.buffer.begin() + 20) == B(gp.value.begin(), gp.value.end()));
        CHECK(B(full.buffer.begin() + 20, full.buffer.end()) == sub.buffer);
    }
    DONE();
}

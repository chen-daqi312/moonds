// DataSubmessageEncoder: one block per theory statement DT1..DT15.
#include "moonds/rtps/CDRMessageCreator.hpp"

#include <cstdio>
#include <vector>

using namespace moonds::rtps;
using V = std::vector<std::uint8_t>;

static int failures = 0;
static int checks = 0;
#define CHECK(c) do { ++checks; if (!(c)) { std::fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

static V written(const CDRMessage_t& m) { return V(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static V cat(std::initializer_list<V> parts) {
    V out;
    for (const V& p : parts) out.insert(out.end(), p.begin(), p.end());
    return out;
}

static SubmsgData_t sample(bool bigBody) {
    SubmsgData_t d;
    d.flags[0] = bigBody;
    d.flags[1] = true;  // inline QoS
    d.flags[2] = true;  // payload
    d.endiannessFlag = true;
    d.inlineQosFlag = true;
    d.dataFlag = true;
    d.keyFlag = false;
    d.readerId.entityKey = {1, 2, 3}; d.readerId.entityKind = 4;
    d.writerId.entityKey = {5, 6, 7}; d.writerId.entityKind = 8;
    d.writerSN.high = 0; d.writerSN.low = 5;
    Parameter_t p; p.parameterId = 0x0070; p.value = {0xAA, 0xBB, 0xCC, 0xDD};
    d.inlineQos.push_back(p);
    d.serializedPayload = {1, 2, 3, 4, 5};
    return d;
}

// Body octets only: the submessage minus its 4-octet header.
static V bodyOf(SubmsgData_t d) {
    CDRMessageCreator c;
    CDRMessage_t m;
    if (!c.createSubmessageData(&m, &d)) return {};
    V w = written(m);
    return V(w.begin() + 4, w.end());
}

int main() {
    CDRMessageCreator c;
    const V bigPrefix = {0, 0, 0, 16, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 5};
    const V littlePrefix = {0, 0, 16, 0, 4, 3, 2, 1, 8, 7, 6, 5, 0, 0, 0, 0, 5, 0, 0, 0};
    const V bigQos = {0x00, 0x70, 0x00, 0x04, 0xDD, 0xCC, 0xBB, 0xAA, 0x00, 0x01, 0x00, 0x00};
    const V littleQos = {0x70, 0x00, 0x04, 0x00, 0xAA, 0xBB, 0xCC, 0xDD, 0x01, 0x00, 0x00, 0x00};

    {  // DT1 data_endian: flags[0] set -> BIGEND body, clear -> LITTLEEND body
        const V big = bodyOf(sample(true)), little = bodyOf(sample(false));
        CHECK(big.size() >= 20 && V(big.begin(), big.begin() + 20) == bigPrefix);
        CHECK(little.size() >= 20 && V(little.begin(), little.begin() + 20) == littlePrefix);
        SubmsgData_t d = sample(true);
        CDRMessage_t m;
        CHECK(c.createSubmessageData(&m, &d) && m.msg_endian == BIGEND);
    }
    {  // DT2 dataBody_prefix: extraFlags 0, octetsToInlineQos 16, readerId, writerId, writerSN
        SubmsgData_t d = sample(true);
        d.flags[1] = d.flags[2] = d.flags[3] = false;
        CHECK(bodyOf(d) == bigPrefix);
        CHECK(RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG == 16);
    }
    {  // DT3 qosBlock_spec: 4 + length per parameter, then PID_SENTINEL and length 0
        SubmsgData_t d = sample(false);
        d.flags[2] = false;
        Parameter_t q; q.parameterId = 0x0005; q.value = {9, 9};
        d.inlineQos.push_back(q);
        V b = bodyOf(d);
        CHECK(b.size() == 20 + (4 + 4) + (4 + 2) + 4);
        CHECK((V(b.end() - 4, b.end()) == V{0x01, 0x00, 0x00, 0x00}));
        d.inlineQos.clear();  // empty list: sentinel only
        CHECK(bodyOf(d).size() == 24);
    }
    {  // DT4 data_payload_orient: native in DEFAULT_ENDIAN, reversed as a whole otherwise
        SubmsgData_t d = sample(DEFAULT_ENDIAN == BIGEND);
        d.flags[1] = false;
        V b = bodyOf(d);
        CHECK((V(b.begin() + 20, b.end()) == V{1, 2, 3, 4, 5}));
        SubmsgData_t r = sample(DEFAULT_ENDIAN != BIGEND);
        r.flags[1] = false;
        V rb = bodyOf(r);
        CHECK((V(rb.begin() + 20, rb.end()) == V{5, 4, 3, 2, 1}));
    }
    {  // DT5 dataBody_length: 20 + QoS if flags[1] + payload if flags[2] || flags[3]
        for (int mask = 0; mask < 8; ++mask) {
            SubmsgData_t d = sample(false);
            d.flags[1] = mask & 1; d.flags[2] = mask & 2; d.flags[3] = mask & 4;
            const std::size_t want = 20 + (d.flags[1] ? 12 : 0) + ((d.flags[2] || d.flags[3]) ? 5 : 0);
            CHECK(bodyOf(d).size() == want);
        }
    }
    {  // DT6 dataBody_ignores_bool_fields
        SubmsgData_t a = sample(true), b = sample(true);
        b.inlineQosFlag = false; b.dataFlag = false; b.keyFlag = true;
        CHECK(bodyOf(a) == bodyOf(b));
        SubmsgData_t z = sample(true);
        z.flags[1] = z.flags[2] = false;  // gates closed, bool fields still set
        CHECK(bodyOf(z).size() == 20);
    }
    {  // DT7 data_flagsOctet: 0x80 E + 0x40 Q + 0x20 D + 0x10 K
        for (int mask = 0; mask < 16; ++mask) {
            SubmsgData_t d = sample(false);
            d.endiannessFlag = mask & 8; d.inlineQosFlag = mask & 4; d.dataFlag = mask & 2; d.keyFlag = mask & 1;
            CDRMessage_t m;
            CHECK(c.createSubmessageData(&m, &d));
            CHECK(m.buffer[1] == (mask & 8 ? 0x80 : 0) + (mask & 4 ? 0x40 : 0) + (mask & 2 ? 0x20 : 0) + (mask & 1 ? 0x10 : 0));
        }
    }
    {  // DT8 data_low_flags_cleared: later calls see different gates
        SubmsgData_t d = sample(true);
        d.keyFlag = true;
        CDRMessage_t m;
        c.createSubmessageData(&m, &d);
        CHECK(!d.flags[0] && !d.flags[1] && !d.flags[2] && !d.flags[3]);
        CHECK(d.flags[4] && d.flags[5] && d.flags[6] && d.flags[7]);
        CDRMessage_t m2;
        c.createSubmessageData(&m2, &d);  // flags[0..3] now clear: LITTLEEND body, no QoS, no payload
        CHECK(m2.w_pos == 4 + 20 && m2.msg_endian == LITTLEEND);
    }
    {  // DT9 data_kind_octet: the struct's submessageId
        SubmsgData_t d = sample(false);
        d.submessageId = 0x42;
        CDRMessage_t m;
        CHECK(c.createSubmessageData(&m, &d) && m.buffer[0] == 0x42);
        SubmsgData_t e = sample(false);
        CDRMessage_t n;
        CHECK(c.createSubmessageData(&n, &e) && n.buffer[0] == DATA && DATA == 0x15);
    }
    {  // DT10: a fitting body yields header ++ body (no throw)
        SubmsgData_t d = sample(true);
        CDRMessage_t m;
        bool ok = false, threw = false;
        try { ok = c.createSubmessageData(&m, &d); } catch (...) { threw = true; }
        CHECK(ok && !threw);
        V body = cat({bigPrefix, bigQos, {5, 4, 3, 2, 1}});
        CHECK(written(m) == cat({{0x15, 0xE0, 0x00, static_cast<std::uint8_t>(body.size())}, body}));
        SubmsgData_t l = sample(false);
        CDRMessage_t lm;
        CHECK(c.createSubmessageData(&lm, &l));
        CHECK(written(lm) == cat({{0x15, 0xE0, 37, 0x00}, littlePrefix, littleQos, {1, 2, 3, 4, 5}}));
        // largest fitting body: exactly RTPSMESSAGE_MAX_SIZE
        SubmsgData_t full = sample(false);
        full.flags[1] = false;
        full.serializedPayload.assign(RTPSMESSAGE_MAX_SIZE - 20, 0x5A);
        CDRMessage_t fm;
        CHECK(c.createSubmessageData(&fm, &full) && fm.w_pos == 4 + RTPSMESSAGE_MAX_SIZE);
    }
    {  // DT11 createSubmessageData_tooLong: caught inside, false
        SubmsgData_t d = sample(false);
        d.flags[1] = false;
        d.serializedPayload.assign(RTPSMESSAGE_MAX_SIZE - 19, 0x5A);
        CDRMessage_t m;
        bool ok = true, threw = false;
        try { ok = c.createSubmessageData(&m, &d); } catch (...) { threw = true; }
        CHECK(!ok && !threw);
    }
    {  // DT12: a fitting body -> createMessageData returns true with the full message
        SubmsgData_t d = sample(true);
        std::array<std::uint8_t, 12> prefix{};
        for (int i = 0; i < 12; ++i) prefix[i] = static_cast<std::uint8_t>(0xA0 + i);
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, prefix, &d));
        V w = written(m);
        CHECK((V(w.begin(), w.begin() + 8) == V{'R', 'T', 'P', 'S', 2, 1, 0, 0}));
        CHECK(V(w.begin() + 8, w.begin() + 20) == V(prefix.begin(), prefix.end()));
        CHECK(w[20] == DATA && w[21] == 0xE0);
    }
    {  // DT13: a too-long body -> false, never a header-only "success"
        SubmsgData_t d = sample(false);
        d.flags[1] = false;
        d.serializedPayload.assign(RTPSMESSAGE_MAX_SIZE, 1);
        CDRMessage_t m;
        CHECK(!c.createMessageData(&m, {}, &d));
    }
    {  // DT14 data_leak: no heap CDRMessage_t is left behind (LeakSanitizer in the ASan build)
        for (int i = 0; i < 64; ++i) {
            SubmsgData_t d = sample(i & 1);
            CDRMessage_t m;
            CHECK(c.createMessageData(&m, {}, &d));
        }
    }
    {  // DT15 data_intended_length: 20 + 4 + body
        for (int mask = 0; mask < 8; ++mask) {
            SubmsgData_t d = sample(mask & 4);
            d.flags[1] = mask & 1; d.flags[2] = mask & 2;
            const std::size_t body = bodyOf(d).size();
            SubmsgData_t e = sample(mask & 4);
            e.flags[1] = mask & 1; e.flags[2] = mask & 2;
            CDRMessage_t m;
            CHECK(c.createMessageData(&m, {}, &e) && m.w_pos == 24 + body);
        }
    }

    if (failures) {
        std::fprintf(stderr, "data_submessage_test: %d of %d checks failed\n", failures, checks);
        return 1;
    }
    std::printf("data_submessage_test: all %d checks passed\n", checks);
    return 0;
}

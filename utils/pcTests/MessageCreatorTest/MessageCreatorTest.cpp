// MessageCreatorTest: port of utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp
// Tests CDRMessageCreator::createMessageData — the full RTPS message path
// (20-byte header + DATA submessage).  One function per test area so each
// sentence in the theory maps to exactly one named function.
#include "moonds/rtps/CDRMessageCreator.hpp"

#include <array>
#include <cstdio>
#include <cstring>
#include <vector>

using namespace moonds::rtps;
using V = std::vector<std::uint8_t>;

static int g_failures = 0;
static int g_checks   = 0;

#define CHECK(cond) \
    do { \
        ++g_checks; \
        if (!(cond)) { \
            std::fprintf(stderr, "FAIL %s:%d  %s\n", __FILE__, __LINE__, #cond); \
            ++g_failures; \
        } \
    } while (0)

static V written(const CDRMessage_t& m)
{
    return V(m.buffer.begin(), m.buffer.begin() + m.w_pos);
}

// Build a minimal but valid SubmsgData_t with one inline-QoS parameter and a
// small serialized payload.
static SubmsgData_t makeSample(bool bigEndianBody)
{
    SubmsgData_t d;
    d.flags[0]        = bigEndianBody;   // selects body endianness
    d.flags[1]        = true;            // include inline QoS
    d.flags[2]        = true;            // include payload
    d.endiannessFlag  = bigEndianBody;
    d.inlineQosFlag   = true;
    d.dataFlag        = true;
    d.keyFlag         = false;
    d.readerId.entityKey  = {0x00, 0x00, 0x01};  d.readerId.entityKind  = 0x04;
    d.writerId.entityKey  = {0x00, 0x00, 0x01};  d.writerId.entityKind  = 0x03;
    d.writerSN.high   = 0;  d.writerSN.low = 1;
    Parameter_t p;  p.parameterId = 0x0070;  p.value = {0xDE, 0xAD, 0xBE, 0xEF};
    d.inlineQos.push_back(p);
    d.serializedPayload = {0x01, 0x02, 0x03};
    return d;
}

// MessageDataTest — tests all theory statements about createMessageData.
static void MessageDataTest()
{
    CDRMessageCreator c;

    // MD1 rtps_magic: the first four bytes of every message are 'R','T','P','S'.
    {
        SubmsgData_t d = makeSample(false);
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, {}, &d));
        V w = written(m);
        CHECK(w.size() >= 4);
        CHECK(w[0] == 'R' && w[1] == 'T' && w[2] == 'P' && w[3] == 'S');
    }

    // MD2 rtps_version: bytes 4-5 carry protocol version 2.1.
    {
        SubmsgData_t d = makeSample(false);
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, {}, &d));
        V w = written(m);
        CHECK(w.size() >= 6 && w[4] == 2 && w[5] == 1);
    }

    // MD3 guid_prefix: the 12-byte GUID prefix supplied by the caller appears
    // at bytes 8..19 of the message.
    {
        std::array<std::uint8_t, 12> prefix{};
        for (int i = 0; i < 12; ++i) prefix[i] = static_cast<std::uint8_t>(0x10 + i);
        SubmsgData_t d = makeSample(false);
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, prefix, &d));
        V w = written(m);
        CHECK(w.size() >= 20);
        CHECK(V(w.begin() + 8, w.begin() + 20) == V(prefix.begin(), prefix.end()));
    }

    // MD4 data_submessage_kind: byte 20 of the message is the DATA submessage id (0x15).
    {
        SubmsgData_t d = makeSample(false);
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, {}, &d));
        V w = written(m);
        CHECK(w.size() > 20 && w[20] == DATA && DATA == 0x15);
    }

    // MD5 total_length: message is 20 (header) + 4 (submessage header) + body bytes.
    {
        SubmsgData_t d = makeSample(false);
        d.flags[1] = false;  // no inline QoS
        d.flags[2] = false;  // no payload
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, {}, &d));
        // body = 20 fixed bytes (prefix + ids + SN); submsg header = 4; msg header = 20
        CHECK(m.w_pos == 20 + 4 + 20);
    }

    // MD6 overflow_returns_false: a payload that pushes the message beyond
    // RTPSMESSAGE_MAX_SIZE causes createMessageData to return false without throwing.
    {
        SubmsgData_t d = makeSample(false);
        d.flags[1] = false;
        d.serializedPayload.assign(RTPSMESSAGE_MAX_SIZE, 0x5A);
        CDRMessage_t m;
        bool ok = true, threw = false;
        try { ok = c.createMessageData(&m, {}, &d); } catch (...) { threw = true; }
        CHECK(!ok && !threw);
    }

    // MD7 valid_just_fits: a payload that makes the body exactly RTPSMESSAGE_MAX_SIZE
    // bytes is accepted and the returned message has w_pos == 20 + 4 + RTPSMESSAGE_MAX_SIZE.
    {
        SubmsgData_t d = makeSample(false);
        d.flags[1] = false;
        d.serializedPayload.assign(RTPSMESSAGE_MAX_SIZE - 20, 0xAB);
        CDRMessage_t m;
        bool ok = false, threw = false;
        try { ok = c.createMessageData(&m, {}, &d); } catch (...) { threw = true; }
        CHECK(ok && !threw);
        CHECK(m.w_pos == 20 + 4 + RTPSMESSAGE_MAX_SIZE);
    }

    // MD8 repeated_calls_independent: two successive calls each produce the
    // correct full message regardless of internal state.
    {
        SubmsgData_t d1 = makeSample(true);
        SubmsgData_t d2 = makeSample(false);
        CDRMessage_t m1, m2;
        CHECK(c.createMessageData(&m1, {}, &d1));
        CHECK(c.createMessageData(&m2, {}, &d2));
        V w1 = written(m1), w2 = written(m2);
        CHECK(w1[0] == 'R' && w2[0] == 'R');
        CHECK(w1.size() == w2.size());   // same structs, only endian differs
    }

    // MD9 zero_prefix_allowed: an all-zero GUID prefix is legal.
    {
        std::array<std::uint8_t, 12> zero{};
        SubmsgData_t d = makeSample(false);
        CDRMessage_t m;
        CHECK(c.createMessageData(&m, zero, &d));
        V w = written(m);
        CHECK(V(w.begin() + 8, w.begin() + 20) == V(zero.begin(), zero.end()));
    }

    // MD10 no_leak: 32 consecutive createMessageData calls produce no heap
    // leaks (LeakSanitizer running inside the ASan build catches them).
    {
        for (int i = 0; i < 32; ++i) {
            SubmsgData_t d = makeSample(i & 1);
            CDRMessage_t m;
            CHECK(c.createMessageData(&m, {}, &d));
        }
    }
}

int main()
{
    MessageDataTest();

    if (g_failures > 0) {
        std::fprintf(stderr,
            "MessageCreatorTest: %d of %d checks FAILED\n",
            g_failures, g_checks);
        return 1;
    }
    std::printf("MessageCreatorTest: all %d checks passed\n", g_checks);
    return 0;
}


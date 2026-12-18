// AckNackSubmessageEncoder: one block per theory statement AN1..AN12.
#include "moonds/rtps/CDRMessageCreator.hpp"

#include <cstdio>
#include <vector>

using namespace moonds::rtps;
using V = std::vector<std::uint8_t>;

static int failures = 0;
static int checks = 0;
#define CHECK(c) do { ++checks; if (!(c)) { \
    std::fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); \
    ++failures; } } while (0)

static V written(const CDRMessage_t& m) {
    return V(m.buffer.begin(), m.buffer.begin() + m.w_pos);
}
static V tail(const V& v, std::size_t from) {
    return from <= v.size() ? V(v.begin() + from, v.end()) : V{};
}

// Sample ACKNACK struct; bigBody=true -> flags[0] set -> BIGEND body.
static SubmsgAcknack_t an(bool bigBody) {
    SubmsgAcknack_t a;
    a.flags[0] = bigBody;
    a.endiannessFlag = true;
    a.finalFlag = true;
    a.readerId.entityKey  = {1, 2, 3}; a.readerId.entityKind  = 4;
    a.writerId.entityKey  = {5, 6, 7}; a.writerId.entityKind  = 8;
    a.readerSNState.base.high = 0;
    a.readerSNState.base.low  = 5;
    a.readerSNState.bitmap    = {true, false, true};
    a.count = 7;
    return a;
}

// Body octets for the sample (big-endian): ids then base then count.
// readerId big: 1 2 3 4; writerId big: 5 6 7 8
// base = 0*2^32+5 → 0 0 0 0 0 0 0 5; count=7 → 0 0 0 7
static const V bodyBig  = {1,2,3,4, 5,6,7,8, 0,0,0,0,0,0,0,5, 0,0,0,7};
// readerId little: 4 3 2 1; writerId little: 8 7 6 5
// base little: 5 0 0 0 0 0 0 0; count little: 7 0 0 0
static const V bodyLittle = {4,3,2,1, 8,7,6,5, 5,0,0,0,0,0,0,0, 7,0,0,0};

int main() {
    CDRMessageCreator c;
    std::array<std::uint8_t, 12> prefix{};
    for (int i = 0; i < 12; ++i) prefix[i] = static_cast<std::uint8_t>(0xC0 + i);

    {  // AN1 an_endian_set: flags[0] set → BIGEND body
        SubmsgAcknack_t a = an(true);
        CDRMessage_t m;
        CHECK(c.createSubmessageAcknack(&m, &a) && m.msg_endian == BIGEND);
        CHECK(tail(written(m), 4) == bodyBig);
    }
    {  // AN2 an_endian_clear: flags[0] clear → LITTLEEND body
        SubmsgAcknack_t a = an(false);
        CDRMessage_t m;
        CHECK(c.createSubmessageAcknack(&m, &a) && m.msg_endian == LITTLEEND);
        CHECK(tail(written(m), 4) == bodyLittle);
    }
    {  // AN3 anBody_order: readerId, writerId, readerSNState, count
        SubmsgAcknack_t a = an(true);
        CDRMessage_t m;
        c.createSubmessageAcknack(&m, &a);
        V w = tail(written(m), 4);
        CHECK((V(w.begin(), w.begin() + 4) == V{1, 2, 3, 4}));  // readerId
        CHECK((V(w.begin() + 4, w.begin() + 8) == V{5, 6, 7, 8}));  // writerId
        CHECK((V(w.begin() + 8, w.begin() + 16) == V{0,0,0,0,0,0,0,5}));  // base
        CHECK((V(w.begin() + 16, w.begin() + 20) == V{0, 0, 0, 7}));  // count
    }
    {  // AN4 anBody_length: 4+4+8+4 = 20; total submessage = 24
        SubmsgAcknack_t a = an(true);
        CDRMessage_t m;
        c.createSubmessageAcknack(&m, &a);
        CHECK(m.w_pos == 4 + 20);
        // length field in submessage header (big endian body):
        CHECK(m.buffer[2] == 0 && m.buffer[3] == 20);
        SubmsgAcknack_t b = an(false);
        CDRMessage_t n;
        c.createSubmessageAcknack(&n, &b);
        // length field in submessage header (little endian body):
        CHECK(n.buffer[2] == 20 && n.buffer[3] == 0);
    }
    {  // AN5 anBody_ignores_bitmap: same body regardless of bitmap content
        SubmsgAcknack_t a = an(true), b = an(true);
        b.readerSNState.bitmap = std::vector<bool>(256, true);
        CDRMessage_t ma, mb;
        c.createSubmessageAcknack(&ma, &a);
        c.createSubmessageAcknack(&mb, &b);
        CHECK(written(ma) == written(mb));
    }
    {  // AN6 an_flagsOctet: 0x80*E + 0x40*F
        for (int mask = 0; mask < 4; ++mask) {
            SubmsgAcknack_t a = an(false);
            a.endiannessFlag = mask & 2;
            a.finalFlag      = mask & 1;
            // extra incoming flags do not bleed into the output octet
            a.flags[2] = a.flags[4] = true;
            CDRMessage_t m;
            CHECK(c.createSubmessageAcknack(&m, &a));
            const std::uint8_t want =
                static_cast<std::uint8_t>((mask & 2 ? 0x80 : 0) + (mask & 1 ? 0x40 : 0));
            CHECK(m.buffer[1] == want);
        }
    }
    {  // AN7 an_flag0_cleared: after the call flags[0] is cleared
        SubmsgAcknack_t a = an(true);
        a.endiannessFlag = false;
        CDRMessage_t m;
        c.createSubmessageAcknack(&m, &a);
        CHECK(!a.flags[0]);
        // A second call now reads flags[0]=false → LITTLEEND body
        CDRMessage_t m2;
        c.createSubmessageAcknack(&m2, &a);
        CHECK(m2.msg_endian == LITTLEEND && tail(written(m2), 4) == bodyLittle);
    }
    {  // AN8 an_kind_octet: id from struct, not forced to ACKNACK
        SubmsgAcknack_t a = an(false);
        a.submessageId = 0x55;
        CDRMessage_t m;
        CHECK(c.createSubmessageAcknack(&m, &a) && m.buffer[0] == 0x55);
        SubmsgAcknack_t b = an(false);
        CDRMessage_t n;
        CHECK(c.createSubmessageAcknack(&n, &b) && n.buffer[0] == ACKNACK && ACKNACK == 0x06);
    }
    {  // AN9: no throw, createSubmessageAcknack returns true; intended 24 octets
        SubmsgAcknack_t a = an(true);
        CDRMessage_t m;
        bool ok = false, threw = false;
        try { ok = c.createSubmessageAcknack(&m, &a); } catch (...) { threw = true; }
        CHECK(ok && !threw);
        V want = {ACKNACK, 0xC0, 0, 20};
        want.insert(want.end(), bodyBig.begin(), bodyBig.end());
        CHECK(written(m) == want);
    }
    {  // AN10: createMessageAcknack returns true with header ++ submessage
        SubmsgAcknack_t a = an(true);
        CDRMessage_t m;
        CHECK(c.createMessageAcknack(&m, prefix, &a));
        V w = written(m);
        CHECK((V(w.begin(), w.begin() + 8) == V{'R', 'T', 'P', 'S', 2, 1, 0, 0}));
        CHECK(V(w.begin() + 8, w.begin() + 20) == V(prefix.begin(), prefix.end()));
        CHECK(w[20] == ACKNACK && tail(w, 24) == bodyBig);
    }
    {  // AN11 an_leak: repeated calls leave nothing behind (LeakSanitizer)
        for (int i = 0; i < 64; ++i) {
            SubmsgAcknack_t a = an(i & 1);
            CDRMessage_t m;
            CHECK(c.createMessageAcknack(&m, prefix, &a));
        }
    }
    {  // AN12 an_intended_length: 20 + 4 + 20 = 44 octets
        for (int e = 0; e < 2; ++e) {
            SubmsgAcknack_t a = an(e);
            CDRMessage_t m;
            CHECK(c.createMessageAcknack(&m, prefix, &a) && m.w_pos == 44);
        }
    }

    if (failures) {
        std::fprintf(stderr, "acknack_submessage_test: %d of %d checks failed\n",
                     failures, checks);
        return 1;
    }
    std::printf("acknack_submessage_test: all %d checks passed\n", checks);
    return 0;
}


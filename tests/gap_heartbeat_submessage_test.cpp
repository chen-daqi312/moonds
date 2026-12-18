// GapSubmessageEncoder (GP1..GP12) and HeartbeatSubmessageEncoder (HB1..HB11):
// one block per theory statement.
#include "moonds/rtps/CDRMessageCreator.hpp"

#include <cstdio>
#include <vector>

using namespace moonds::rtps;
using V = std::vector<std::uint8_t>;

static int failures = 0;
static int checks = 0;
#define CHECK(c) do { ++checks; if (!(c)) { std::fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

static V written(const CDRMessage_t& m) { return V(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static V tail(const V& v, std::size_t from) { return from <= v.size() ? V(v.begin() + from, v.end()) : V{}; }

static SubmsgGap_t gap(bool bigBody) {
    SubmsgGap_t g;
    g.flags[0] = bigBody;
    g.endiannessFlag = true;
    g.readerId.entityKey = {1, 2, 3}; g.readerId.entityKind = 4;
    g.writerId.entityKey = {5, 6, 7}; g.writerId.entityKind = 8;
    g.gapStart.low = 3;
    g.gapList.base.low = 7;
    g.gapList.bitmap = {true, false, true};
    return g;
}

static SubmsgHeartbeat_t hb(bool bigBody) {
    SubmsgHeartbeat_t h;
    h.flags[0] = bigBody;
    h.endiannessFlag = true;
    h.finalFlag = true;
    h.livelinessFlag = false;
    h.readerId.entityKey = {1, 2, 3}; h.readerId.entityKind = 4;
    h.writerId.entityKey = {5, 6, 7}; h.writerId.entityKind = 8;
    h.firstSN.low = 1;
    h.lastSN.low = 9;
    h.count = 2;
    return h;
}

int main() {
    CDRMessageCreator c;
    std::array<std::uint8_t, 12> prefix{};
    for (int i = 0; i < 12; ++i) prefix[i] = static_cast<std::uint8_t>(0xB0 + i);
    const V ids_big = {1, 2, 3, 4, 5, 6, 7, 8}, ids_little = {4, 3, 2, 1, 8, 7, 6, 5};

    // ---------------- GAP ----------------
    const V gapBig = [&] { V v = ids_big; for (auto o : {0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7}) v.push_back(o); return v; }();
    const V gapLittle = [&] { V v = ids_little; for (auto o : {0, 0, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0}) v.push_back(o); return v; }();
    {  // GP1 gap_endian_set, GP3 gapBody_order
        SubmsgGap_t g = gap(true);
        CDRMessage_t m;
        CHECK(c.createSubmessageGap(&m, &g) && m.msg_endian == BIGEND);
        CHECK(tail(written(m), 4) == gapBig);
    }
    {  // GP2 gap_endian_clear, GP3
        SubmsgGap_t g = gap(false);
        CDRMessage_t m;
        CHECK(c.createSubmessageGap(&m, &g) && m.msg_endian == LITTLEEND);
        CHECK(tail(written(m), 4) == gapLittle);
    }
    {  // GP4 gapBody_length: 24, also in the header's length field
        SubmsgGap_t g = gap(true);
        CDRMessage_t m;
        c.createSubmessageGap(&m, &g);
        CHECK(m.w_pos == 4 + 24 && m.buffer[2] == 0 && m.buffer[3] == 24);
        SubmsgGap_t l = gap(false);
        CDRMessage_t n;
        c.createSubmessageGap(&n, &l);
        CHECK(n.buffer[2] == 24 && n.buffer[3] == 0);
    }
    {  // GP5 gapBody_ignores_bitmap
        SubmsgGap_t a = gap(true), b = gap(true);
        b.gapList.bitmap = std::vector<bool>(256, true);
        CDRMessage_t ma, mb;
        c.createSubmessageGap(&ma, &a); c.createSubmessageGap(&mb, &b);
        CHECK(written(ma) == written(mb));
    }
    {  // GP6 gap_flagsOctet: 0x80 E
        for (int e = 0; e < 2; ++e) {
            SubmsgGap_t g = gap(false);
            g.endiannessFlag = e;
            g.flags[3] = g.flags[5] = true;  // other incoming flags never reach the octet
            CDRMessage_t m;
            CHECK(c.createSubmessageGap(&m, &g) && m.buffer[1] == (e ? 0x80 : 0x00));
        }
    }
    {  // GP7 gap_flag0_cleared
        SubmsgGap_t g = gap(true);
        g.endiannessFlag = false;
        CDRMessage_t m;
        c.createSubmessageGap(&m, &g);
        CHECK(!g.flags[0]);
        CDRMessage_t m2;
        c.createSubmessageGap(&m2, &g);  // second call: LITTLEEND body
        CHECK(m2.msg_endian == LITTLEEND && tail(written(m2), 4) == gapLittle);
    }
    {  // GP8 gap_kind_octet
        SubmsgGap_t g = gap(false);
        g.submessageId = 0x33;
        CDRMessage_t m;
        CHECK(c.createSubmessageGap(&m, &g) && m.buffer[0] == 0x33);
        SubmsgGap_t d = gap(false);
        CDRMessage_t n;
        CHECK(c.createSubmessageGap(&n, &d) && n.buffer[0] == GAP && GAP == 0x08);
    }
    {  // GP9: no throw, true, the intended 28-octet submessage
        SubmsgGap_t g = gap(true);
        CDRMessage_t m;
        bool ok = false, threw = false;
        try { ok = c.createSubmessageGap(&m, &g); } catch (...) { threw = true; }
        CHECK(ok && !threw);
        V want = {GAP, 0x80, 0, 24};
        want.insert(want.end(), gapBig.begin(), gapBig.end());
        CHECK(written(m) == want);
    }
    {  // GP10: createMessageGap returns true with header ++ submessage
        SubmsgGap_t g = gap(true);
        CDRMessage_t m;
        CHECK(c.createMessageGap(&m, prefix, &g));
        V w = written(m);
        CHECK((V(w.begin(), w.begin() + 8) == V{'R', 'T', 'P', 'S', 2, 1, 0, 0}));
        CHECK(V(w.begin() + 8, w.begin() + 20) == V(prefix.begin(), prefix.end()));
        CHECK(tail(w, 24) == gapBig && w[20] == GAP);
    }
    {  // GP11 gap_leak: repeated calls leave nothing behind (LeakSanitizer)
        for (int i = 0; i < 64; ++i) {
            SubmsgGap_t g = gap(i & 1);
            CDRMessage_t m;
            CHECK(c.createMessageGap(&m, prefix, &g));
        }
    }
    {  // GP12 gap_intended_length: 48
        for (int e = 0; e < 2; ++e) {
            SubmsgGap_t g = gap(e);
            CDRMessage_t m;
            CHECK(c.createMessageGap(&m, prefix, &g) && m.w_pos == 48);
        }
    }

    // ---------------- HEARTBEAT ----------------
    const V hbBig = [&] { V v = ids_big; for (auto o : {0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 2}) v.push_back(o); return v; }();
    const V hbLittle = [&] { V v = ids_little; for (auto o : {0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0}) v.push_back(o); return v; }();
    {  // HB1 hb_endian_set, HB3 hbBody_order
        SubmsgHeartbeat_t h = hb(true);
        CDRMessage_t m;
        CHECK(c.createSubmessageHeartbeat(&m, &h) && m.msg_endian == BIGEND);
        CHECK(tail(written(m), 4) == hbBig);
    }
    {  // HB2 hb_endian_clear, HB3
        SubmsgHeartbeat_t h = hb(false);
        CDRMessage_t m;
        CHECK(c.createSubmessageHeartbeat(&m, &h) && m.msg_endian == LITTLEEND);
        CHECK(tail(written(m), 4) == hbLittle);
    }
    {  // HB4 hbBody_length: 28, also in the header's length field
        SubmsgHeartbeat_t h = hb(true);
        CDRMessage_t m;
        c.createSubmessageHeartbeat(&m, &h);
        CHECK(m.w_pos == 4 + 28 && m.buffer[2] == 0 && m.buffer[3] == 28);
        SubmsgHeartbeat_t n = hb(true);
        n.count = -1;  // signed count, two's complement
        CDRMessage_t mn;
        c.createSubmessageHeartbeat(&mn, &n);
        CHECK((tail(written(mn), 28) == V{0xFF, 0xFF, 0xFF, 0xFF}));
    }
    {  // HB5 hb_flagsOctet: 0x80 E + 0x40 F + 0x20 L
        for (int mask = 0; mask < 8; ++mask) {
            SubmsgHeartbeat_t h = hb(false);
            h.endiannessFlag = mask & 4; h.finalFlag = mask & 2; h.livelinessFlag = mask & 1;
            h.flags[2] = true;  // other incoming flags never reach the octet
            CDRMessage_t m;
            CHECK(c.createSubmessageHeartbeat(&m, &h));
            CHECK(m.buffer[1] == (mask & 4 ? 0x80 : 0) + (mask & 2 ? 0x40 : 0) + (mask & 1 ? 0x20 : 0));
        }
    }
    {  // HB6 hb_flag0_cleared
        SubmsgHeartbeat_t h = hb(true);
        h.endiannessFlag = false;
        CDRMessage_t m;
        c.createSubmessageHeartbeat(&m, &h);
        CHECK(!h.flags[0]);
        CDRMessage_t m2;
        c.createSubmessageHeartbeat(&m2, &h);
        CHECK(m2.msg_endian == LITTLEEND && tail(written(m2), 4) == hbLittle);
    }
    {  // HB7 hb_kind_octet
        SubmsgHeartbeat_t h = hb(false);
        h.submessageId = 0x44;
        CDRMessage_t m;
        CHECK(c.createSubmessageHeartbeat(&m, &h) && m.buffer[0] == 0x44);
        SubmsgHeartbeat_t d = hb(false);
        CDRMessage_t n;
        CHECK(c.createSubmessageHeartbeat(&n, &d) && n.buffer[0] == HEARTBEAT && HEARTBEAT == 0x07);
    }
    {  // HB8: no throw, true, the intended 32-octet submessage
        SubmsgHeartbeat_t h = hb(true);
        CDRMessage_t m;
        bool ok = false, threw = false;
        try { ok = c.createSubmessageHeartbeat(&m, &h); } catch (...) { threw = true; }
        CHECK(ok && !threw);
        V want = {HEARTBEAT, 0xC0, 0, 28};
        want.insert(want.end(), hbBig.begin(), hbBig.end());
        CHECK(written(m) == want);
    }
    {  // HB9: createMessageHeartbeat returns true with header ++ submessage
        SubmsgHeartbeat_t h = hb(false);
        CDRMessage_t m;
        CHECK(c.createMessageHeartbeat(&m, prefix, &h));
        V w = written(m);
        CHECK((V(w.begin(), w.begin() + 8) == V{'R', 'T', 'P', 'S', 2, 1, 0, 0}));
        CHECK(V(w.begin() + 8, w.begin() + 20) == V(prefix.begin(), prefix.end()));
        CHECK(tail(w, 24) == hbLittle && w[20] == HEARTBEAT && w[22] == 28 && w[23] == 0);
    }
    {  // HB10 hb_leak: repeated calls leave nothing behind (LeakSanitizer)
        for (int i = 0; i < 64; ++i) {
            SubmsgHeartbeat_t h = hb(i & 1);
            CDRMessage_t m;
            CHECK(c.createMessageHeartbeat(&m, prefix, &h));
        }
    }
    {  // HB11 hb_intended_length: 52
        for (int e = 0; e < 2; ++e) {
            SubmsgHeartbeat_t h = hb(e);
            CDRMessage_t m;
            CHECK(c.createMessageHeartbeat(&m, prefix, &h) && m.w_pos == 52);
        }
    }

    if (failures) {
        std::fprintf(stderr, "gap_heartbeat_submessage_test: %d of %d checks failed\n", failures, checks);
        return 1;
    }
    std::printf("gap_heartbeat_submessage_test: all %d checks passed\n", checks);
    return 0;
}

// One check per HeartbeatSubmessageSerialization theory statement.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B sub(const B& b, size_t from, size_t n) { return B(b.begin() + from, b.begin() + from + n); }

static SubmsgHeartbeat_t sample(bool oldFlag0, bool en, bool fin, bool live) {
    SubmsgHeartbeat_t h;
    h.SubmessageHeader.flags[0] = oldFlag0;
    for (int i = 1; i < 8; ++i) h.SubmessageHeader.flags[i] = true;  // 3..7 must be cleared
    h.endiannessFlag = en; h.finalFlag = fin; h.livelinessFlag = live;
    h.readerId = EntityId_t(0, 0, 3, 0x07); h.writerId = EntityId_t(0, 0, 3, 0x02);
    h.firstSN = {1, 2}; h.lastSN = {3, 0x01020304u}; h.count = -5;
    return h;
}

int main() {
    for (int m8 = 0; m8 < 16; ++m8) {
        const bool old = m8 & 1, en = m8 & 2, fin = m8 & 4, live = m8 & 8;
        SubmsgHeartbeat_t h = sample(old, en, fin, live);
        CDRMessage_t m;
        CHECK(C::createSubmessageHeartbeat(&m, &h));                       // createSubmessageHeartbeat_ok
        B out = bytes(m), body(out.begin() + 4, out.end());
        const bool big = true; (void)old;  // HeartbeatSubmessage.body: the fresh temporary's initial order (BIGEND), never a flag
        auto u32 = [big](uint32_t v) {
            B b{octet(v >> 24), octet(v >> 16), octet(v >> 8), octet(v)};
            return big ? b : B{b[3], b[2], b[1], b[0]};
        };
        CHECK(body.size() == RTPSMESSAGE_HEARTBEAT_BODY_SIZE);              // hbBody_length / hbBody_28
        CHECK((sub(body, 0, 8) == B{0, 0, 3, 7, 0, 0, 3, 2}));             // body_starts_with_ids
        CHECK(sub(body, 8, 4) == u32(1) && sub(body, 12, 4) == u32(2));     // firstSN_at_8
        CHECK(sub(body, 16, 4) == u32(3) && sub(body, 20, 4) == u32(0x01020304u));  // lastSN_at_16
        CHECK(sub(body, 24, 4) == u32(static_cast<uint32_t>(-5)));          // count_last
        CHECK(h.SubmessageHeader.flags[0] == en);                           // flag0
        CHECK(h.SubmessageHeader.flags[1] == fin);                          // flag1
        CHECK(h.SubmessageHeader.flags[2] == live);                         // flag2
        for (int i = 3; i < 8; ++i) CHECK(!h.SubmessageHeader.flags[i]);    // flags_high_clear
        CHECK(h.SubmessageHeader.submessageId == HEARTBEAT);                // kind_unchanged
        CHECK(h.SubmessageHeader.submessageLength == 28);                   // createSubmessageHeartbeat_record
        // layout: header with NEW flags and length 28, then the body
        CHECK(out[0] == HEARTBEAT);
        CHECK(out[1] == octet((en ? 1 : 0) | (fin ? 2 : 0) | (live ? 4 : 0)));
        CHECK(out[2] == 0 && out[3] == 28);  // length in the output's order (BIGEND here)
        // endian_after_update / updated_idem: the updated record serializes in endiannessFlag's order,
        // and a second serialization reproduces itself.
        CDRMessage_t m2, m3; SubmsgHeartbeat_t h2 = h;
        C::createSubmessageHeartbeat(&m2, &h2);
        CHECK(m2.buffer[4 + 8 + 3] == 1);  // body_flag_independent: still the initial order
        SubmsgHeartbeat_t h3 = h2; C::createSubmessageHeartbeat(&m3, &h3);
        CHECK(bytes(m2) == bytes(m3));
    }
    // body_ignores_endiannessFlag: changing only endiannessFlag leaves the body unchanged.
    {
        SubmsgHeartbeat_t a = sample(true, true, false, false), b = sample(true, false, false, false);
        CDRMessage_t ma, mb; C::createSubmessageHeartbeat(&ma, &a); C::createSubmessageHeartbeat(&mb, &b);
        CHECK(sub(bytes(ma), 4, 28) == sub(bytes(mb), 4, 28));
    }
    // createMessageHeartbeat_layout / _ok
    {
        SubmsgHeartbeat_t h = sample(true, true, true, false), h2 = h;
        GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x10 + i);
        CDRMessage_t m;
        CHECK(C::createMessageHeartbeat(&m, gp, &h));
        B out = bytes(m);
        CHECK((sub(out, 0, 4) == B{'R', 'T', 'P', 'S'}));
        CHECK(sub(out, 8, 12) == B(gp.value.begin(), gp.value.end()));
        CDRMessage_t s; C::createSubmessageHeartbeat(&s, &h2);
        CHECK(B(out.begin() + 20, out.end()) == bytes(s));
        CHECK(out.size() == 20 + 4 + 28);
    }
    DONE();
}

// One check per GapSubmessageSerialization theory statement.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B sub(const B& b, size_t from, size_t n) { return B(b.begin() + from, b.begin() + from + n); }

static SubmsgGap_t sample(bool oldFlag0, bool endianness, size_t words) {
    SubmsgGap_t g;
    g.SubmessageHeader.flags[0] = oldFlag0;
    for (int i = 1; i < 8; ++i) g.SubmessageHeader.flags[i] = true;  // must be cleared
    g.endiannessFlag = endianness;
    g.readerId = EntityId_t(0, 0, 2, 0x07); g.writerId = EntityId_t(0, 0, 2, 0x02);
    g.gapStart = {0, 5};
    g.gapList.base = {0, 9}; g.gapList.numBits = 32 * static_cast<uint32_t>(words);
    for (size_t i = 0; i < words; ++i) g.gapList.bitmap.push_back(0xA0B0C0D0u + static_cast<uint32_t>(i));
    return g;
}

int main() {
    for (int old = 0; old < 2; ++old) for (int en = 0; en < 2; ++en) for (size_t w = 0; w <= 3; ++w) {
        SubmsgGap_t g = sample(old, en, w);
        CDRMessage_t m;
        CHECK(C::createSubmessageGap(&m, &g));                             // returns true
        B out = bytes(m), body(out.begin() + 4, out.end());
        const bool big = old;                                               // body order: OLD flag 0
        auto u32 = [big](uint32_t v) {
            B b{octet(v >> 24), octet(v >> 16), octet(v >> 8), octet(v)};
            return big ? b : B{b[3], b[2], b[1], b[0]};
        };
        CHECK(body.size() == 28 + 4 * w);                                   // 28 + 4·words
        CHECK((sub(body, 0, 8) == B{0, 0, 2, 7, 0, 0, 2, 2}));             // readerId, writerId
        CHECK(sub(body, 8, 4) == u32(0) && sub(body, 12, 4) == u32(5));     // gapStart at 8
        CHECK(sub(body, 16, 4) == u32(0) && sub(body, 20, 4) == u32(9));    // gapList base at 16
        CHECK(sub(body, 24, 4) == u32(32 * static_cast<uint32_t>(w)));
        for (size_t i = 0; i < w; ++i) CHECK(sub(body, 28 + 4 * i, 4) == u32(0xA0B0C0D0u + uint32_t(i)));
        // record updated in place: flag 0 = endiannessFlag, 1..7 clear, kind untouched
        CHECK(g.SubmessageHeader.flags[0] == static_cast<bool>(en));
        for (int i = 1; i < 8; ++i) CHECK(!g.SubmessageHeader.flags[i]);
        CHECK(g.SubmessageHeader.submessageId == GAP);
        // header written with the NEW flags and the body length
        CHECK(out[0] == GAP);
        CHECK(out[1] == (en ? 0x01 : 0x00));
        const uint16_t L = static_cast<uint16_t>(body.size());
        CHECK(en ? (out[2] == (L >> 8) && out[3] == (L & 0xFF)) : (out[2] == (L & 0xFF) && out[3] == (L >> 8)));
    }
    // createMessageGap: header with the 12-octet prefix, then the submessage.
    {
        SubmsgGap_t g = sample(true, true, 1), g2 = g;
        GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(i + 1);
        CDRMessage_t m;
        CHECK(C::createMessageGap(&m, gp, &g));
        B out = bytes(m);
        CHECK((sub(out, 0, 4) == B{'R', 'T', 'P', 'S'}));
        CHECK(sub(out, 8, 12) == B(gp.value.begin(), gp.value.end()));
        CDRMessage_t s; C::createSubmessageGap(&s, &g2);
        CHECK(B(out.begin() + 20, out.end()) == bytes(s));
    }
    DONE();
}

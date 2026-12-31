// Unit u9281ff1ed4 — GapSubmessage: one check block per "Source semantics" sentence.
#include <vector>
#include "u9281ff1ed4_check.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;

static SubmsgGap_t gp(uint32_t words, bool e) {
    SubmsgGap_t h;
    h.readerId.value = {{0x11, 0x12, 0x13, 0x14}};
    h.writerId.value = {{0x21, 0x22, 0x23, 0x24}};
    h.gapStart.high = 1; h.gapStart.low = 7;
    h.gapList.base.low = 9; h.gapList.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) h.gapList.bitmap.push_back(0xC0000000u + i);
    h.endiannessFlag = e;
    return h;
}
static CDRMessage_t out(SubmsgGap_t& h) { CDRMessage_t m; C::initCDRMsg(&m, 400); C::createSubmessageGap(&m, &h); return m; }

int main() {
    // S1: body = readerId ++ writerId ++ gapStart ++ gapList = 24 + tail octets.
    for (uint32_t n = 0; n < 4; ++n) { SubmsgGap_t h = gp(n, true); CHECK(out(h).w_pos == 4 + 28 + 4 * n); }
    // S2: body octets independent of endiannessFlag.
    { SubmsgGap_t a = gp(2, true), b = gp(2, false); CDRMessage_t x = out(a), y = out(b);
      CHECK(std::vector<octet>(x.buffer.begin() + 4, x.buffer.end()) == std::vector<octet>(y.buffer.begin() + 4, y.buffer.end())); }
    // S3: flags reset; only bit0 can be set (0 or 1).
    for (int e = 0; e < 2; ++e) { SubmsgGap_t h = gp(0, e);
        for (int i = 0; i < 8; ++i) h.SubmessageHeader.flags[i] = true;
        CHECK(out(h).buffer[1] == (e ? 1 : 0)); }
    // S4: endiannessFlag -> declared endian BIGEND, otherwise LITTLEEND.
    { SubmsgGap_t h = gp(0, true); Endianness_t t = LITTLEEND; C::gapFlagStep(&h, &t); CHECK(t == BIGEND); }
    { SubmsgGap_t h = gp(0, false); Endianness_t t = BIGEND; C::gapFlagStep(&h, &t); CHECK(t == LITTLEEND); }
    // S5: header = caller's submessageId, flags, body length.
    { SubmsgGap_t h = gp(1, true); h.SubmessageHeader.submessageId = 0x42; CDRMessage_t m = out(h);
      CHECK(m.buffer[0] == 0x42); CHECK(u9281::be16(m, 2) == 24 + 4 + 4); }
    // S6: reference capacities give the bare headers (4 and 20 octets).
    { SubmsgGap_t h = gp(1, true); CDRMessage_t m; C::initCDRMsg(&m, 4); C::createSubmessageGap(&m, &h); CHECK(m.w_pos == 4); }
    { SubmsgGap_t h = gp(1, true); CDRMessage_t m; C::initCDRMsg(&m, 20); C::createMessageGap(&m, u9281::prefix(), &h); CHECK(m.w_pos == 20); }
    // S7: full capacity: header ++ submessage header ++ body = 48 + tail.
    for (uint32_t n = 0; n < 3; ++n) { SubmsgGap_t h = gp(n, true); CDRMessage_t m; C::initCDRMsg(&m, 400);
      CHECK(C::createMessageGap(&m, u9281::prefix(), &h)); CHECK(m.w_pos == 20 + 4 + 28 + 4 * n); }
    U9281_DONE();
}

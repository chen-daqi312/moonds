// Unit u9281ff1ed4 — GapSubmessage sentences 1-4 through serializeGapBody / computeGapFlags.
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

int main() {
    // S1: readerId ++ writerId ++ gapStart ++ gapList; field order checked octet by octet.
    for (uint32_t n = 0; n < 3; ++n) {
        SubmsgGap_t h = gp(n, true);
        CDRMessage_t b; C::initCDRMsg(&b, 400);
        CHECK(C::serializeGapBody(&b, &h));
        CHECK(b.w_pos == 24 + 4 + 4 * n);          // 24 + tail (numBits word + bitmap words)
        CHECK(b.buffer[0] == 0x11 && b.buffer[3] == 0x14 && b.buffer[4] == 0x21 && b.buffer[7] == 0x24);
        CHECK(b.buffer[11] == 1 && b.buffer[15] == 7);  // gapStart big-endian high then low
        CHECK(b.buffer[19] == 0 && b.buffer[23] == 9);  // gapList base: high word, then low word
    }
    // S2: the body is BIGEND even if the buffer was little-endian, and independent of the flag.
    { SubmsgGap_t a = gp(2, true), z = gp(2, false);
      CDRMessage_t x, y; C::initCDRMsg(&x, 400); C::initCDRMsg(&y, 400); y.msg_endian = LITTLEEND;
      C::serializeGapBody(&x, &a); C::serializeGapBody(&y, &z);
      CHECK(y.msg_endian == BIGEND);
      CHECK(std::vector<octet>(x.buffer.begin(), x.buffer.begin() + x.w_pos) ==
            std::vector<octet>(y.buffer.begin(), y.buffer.begin() + y.w_pos)); }
    // S3: previous flags ignored; only bit 0, and only when endiannessFlag.
    for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = gp(1, e == 1);
        for (bool& f : h.SubmessageHeader.flags) f = true;
        C::computeGapFlags(&h);
        CHECK(h.SubmessageHeader.flagsOctet() == (e ? 1 : 0));
        C::computeGapFlags(&h);                          // idempotent
        CHECK(h.SubmessageHeader.flagsOctet() == (e ? 1 : 0));
    }
    // S4: endiannessFlag declares BIGEND, otherwise LITTLEEND.
    { SubmsgGap_t t = gp(0, true), f = gp(0, false);
      CHECK(C::computeGapFlags(&t) == BIGEND); CHECK(C::computeGapFlags(&f) == LITTLEEND); }
    U9281_DONE();
}

// Unit u9281ff1ed4 — AckNackSubmessage: one check block per "Source semantics" sentence.
#include <vector>
#include "u9281ff1ed4_check.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;

static SubmsgAcknack_t an(uint32_t words, bool e, bool f) {
    SubmsgAcknack_t h;
    h.readerId.value = {{0x11, 0x12, 0x13, 0x14}};
    h.writerId.value = {{0x21, 0x22, 0x23, 0x24}};
    h.readerSNState.base.low = 0x0A0B0C0Du;
    h.readerSNState.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) h.readerSNState.bitmap.push_back(0xB0000000u + i);
    h.count = 0x01020304;
    h.endiannessFlag = e; h.finalFlag = f;
    return h;
}
static CDRMessage_t out(SubmsgAcknack_t& h) { CDRMessage_t m; C::initCDRMsg(&m, 400); C::createSubmessageAcknack(&m, &h); return m; }

int main() {
    // S1: body = readerId ++ writerId ++ SN set ++ count = 20 + tail octets.
    for (uint32_t n = 0; n < 4; ++n) { SubmsgAcknack_t h = an(n, true, false); CHECK(out(h).w_pos == 4 + 24 + 4 * n); }
    // S2: body octets do not depend on endiannessFlag (fresh BIGEND buffer).
    { SubmsgAcknack_t a = an(2, true, false), b = an(2, false, false);
      CDRMessage_t x = out(a), y = out(b);
      CHECK(std::vector<octet>(x.buffer.begin() + 4, x.buffer.end()) == std::vector<octet>(y.buffer.begin() + 4, y.buffer.end())); }
    // S3: flags reset (previous ignored), only bit0 (E) and bit1 (F) can be set.
    for (int e = 0; e < 2; ++e) for (int f = 0; f < 2; ++f) {
        SubmsgAcknack_t h = an(0, e, f);
        for (int i = 0; i < 8; ++i) h.SubmessageHeader.flags[i] = true;  // caller's old flags
        CDRMessage_t m = out(h);
        CHECK(m.buffer[1] == (e ? 1 : 0) + (f ? 2 : 0));
    }
    // S4: endiannessFlag selects declared msg_endian: BIGEND when set, else LITTLEEND.
    { SubmsgAcknack_t h = an(0, true, false); CHECK(C::computeAcknackFlags(&h) == BIGEND); }
    { SubmsgAcknack_t h = an(0, false, false); CHECK(C::computeAcknackFlags(&h) == LITTLEEND); }
    // S5: header = caller's submessageId (kept), flags, body length big-endian 16 bits.
    { SubmsgAcknack_t h = an(1, true, true); h.SubmessageHeader.submessageId = 0x42; CDRMessage_t m = out(h);
      CHECK(m.buffer[0] == 0x42); CHECK(u9281::be16(m, 2) == 24 + 4); }
    // S6: reference capacities: 4-octet submessage buffer -> bare header; 20-octet message -> bare RTPS header.
    { SubmsgAcknack_t h = an(1, true, false); CDRMessage_t m; C::initCDRMsg(&m, 4); C::createSubmessageAcknack(&m, &h); CHECK(m.w_pos == 4); }
    { SubmsgAcknack_t h = an(1, true, false); CDRMessage_t m; C::initCDRMsg(&m, 20); C::createMessageAcknack(&m, u9281::prefix(), &h); CHECK(m.w_pos == 20); }
    // S7: with enough capacity the message is header ++ submessage header ++ body = 48 + tail.
    for (uint32_t n = 0; n < 3; ++n) { SubmsgAcknack_t h = an(n, true, false); CDRMessage_t m; C::initCDRMsg(&m, 400);
      CHECK(C::createMessageAcknack(&m, u9281::prefix(), &h)); CHECK(m.w_pos == 48 + 4 * n); CHECK(m.buffer[0] == 'R'); }
    U9281_DONE();
}

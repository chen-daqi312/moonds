// Unit u63167d19aa: one check per GapSubmessage sentence.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static SubmsgGap_t sample() {
    SubmsgGap_t h; h.readerId.value = {{1, 2, 3, 4}}; h.writerId.value = {{5, 6, 7, 8}};
    h.gapStart.high = 0; h.gapStart.low = 5; h.gapList.base.high = 0; h.gapList.base.low = 9;
    h.gapList.numBits = 33; h.gapList.bitmap = {0x80000000u, 0x01u}; return h;
}
static const B kBody = {1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 9,
                        0, 0, 0, 33, 0x80, 0, 0, 0, 0, 0, 0, 1};
int main() {
    // S1. Body in a fresh temporary before any flag: readerId, writerId, gapStart, gapList, in the
    // temporary's initial endianness; no count field; the flag (and old flags octet) never change it.
    for (int e = 0; e < 2; ++e) for (int old = 0; old < 256; old += 85) {
        SubmsgGap_t h = sample(); h.endiannessFlag = e;
        for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = (old >> k) & 1;
        CDRMessage_t m; C::createSubmessageGap(&m, &h);
        CHECK(B(m.buffer.begin() + 4, m.buffer.end()) == kBody);
        CHECK(kBody.size() == 28 + 4 * h.gapList.bitmap.size());
        CHECK(B(kBody.begin() + 8, kBody.begin() + 16) == B({0, 0, 0, 0, 0, 0, 0, 5})); }
    // S2. Flags reset to 0, then bit 0 when endiannessFlag; temporary BIGEND when endiannessFlag,
    // LITTLEEND otherwise; one pass equals eight; no other flag bit exists.
    for (int i = 0; i < 2; ++i) {
        SubmsgGap_t a = sample(), b = sample(); a.endiannessFlag = b.endiannessFlag = i;
        Endianness_t ea = LITTLEEND, eb = BIGEND;
        C::gapFlagStep(&a, &ea); for (int k = 0; k < 8; ++k) C::gapFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == i && b.SubmessageHeader.flagsOctet() == i && ea == eb);
        CHECK(ea == (i ? BIGEND : LITTLEEND));
        SubmsgGap_t h = sample(); for (bool& f : h.SubmessageHeader.flags) f = true; h.endiannessFlag = i;
        CDRMessage_t m; C::createSubmessageGap(&m, &h); CHECK(m.buffer[1] == i && m.buffer[1] < 2); }
    // S3. The computed flags are stored back into the caller's header.
    { SubmsgGap_t h = sample(); h.endiannessFlag = true; for (bool& f : h.SubmessageHeader.flags) f = true;
      CDRMessage_t m; C::createSubmessageGap(&m, &h); CHECK(h.SubmessageHeader.flagsOctet() == 1); }
    // S4. Submessage header (caller's id, flags, body length in the output's order) then the body;
    // the output length is set to its position; the result is always true.
    for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = sample(); h.SubmessageHeader.submessageId = 0x42; h.endiannessFlag = false;
        CDRMessage_t m; m.msg_endian = e ? BIGEND : LITTLEEND; C::addOctet(&m, 0xEE);
        CHECK(C::createSubmessageGap(&m, &h));
        CDRMessage_t hdr; hdr.msg_endian = m.msg_endian; C::createSubmessageHeader(&hdr, &h.SubmessageHeader, 36);
        CHECK(m.buffer[0] == 0xEE && m.buffer[1] == 0x42);
        CHECK(B(m.buffer.begin() + 1, m.buffer.begin() + 5) == hdr.buffer);
        CHECK(B(m.buffer.begin() + 5, m.buffer.end()) == kBody);
        CHECK(m.w_pos == 1 + 32 + 4 * 2 && m.length == m.w_pos); }
    // S5. createMessageGap: default RTPS header with the GUID prefix, then the submessage built in a
    // fresh big-endian temporary; length = position; always true; the record carries the flags.
    { GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x10 + i);
      SubmsgGap_t h = sample(); h.endiannessFlag = true;
      CDRMessage_t m; m.msg_endian = LITTLEEND; CHECK(C::createMessageGap(&m, gp, &h));
      Header_t dh; dh.guidPrefix = gp; CDRMessage_t hb; C::createHeader(&hb, &dh);
      CHECK(B(m.buffer.begin(), m.buffer.begin() + 20) == hb.buffer);
      CHECK(B(m.buffer.begin(), m.buffer.begin() + 4) == B({'R', 'T', 'P', 'S'}) && m.buffer[6] == 0 && m.buffer[7] == 0);
      CHECK(B(m.buffer.begin() + 8, m.buffer.begin() + 20) == B(gp.value.begin(), gp.value.end()));
      CHECK(m.buffer[20] == GAP && m.buffer[21] == 1 && m.buffer[22] == 0 && m.buffer[23] == 36);
      CHECK(B(m.buffer.begin() + 24, m.buffer.end()) == kBody);
      CHECK(m.w_pos == 52 + 4 * 2 && m.length == m.w_pos);
      CHECK(h.SubmessageHeader.flagsOctet() == 1); }
    DONE();
}

// Unit u63167d19aa: one check per AckNackSubmessage sentence.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static SubmsgAcknack_t sample() {
    SubmsgAcknack_t h; h.readerId.value = {{1, 2, 3, 4}}; h.writerId.value = {{5, 6, 7, 8}};
    h.readerSNState.base.high = 0; h.readerSNState.base.low = 7; h.readerSNState.numBits = 33;
    h.readerSNState.bitmap = {0x80000000u, 0x01u}; h.count = 3; return h;
}
static const B kBody = {1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 33,
                        0x80, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3};
int main() {
    // S1. Body in a fresh temporary before any flag: readerId, writerId, readerSNState, count, in the
    // temporary's initial endianness; the flags (and the previous flags octet) never change the body.
    for (int i = 0; i < 4; ++i) for (int old = 0; old < 256; old += 85) {
        SubmsgAcknack_t h = sample(); h.endiannessFlag = i & 1; h.finalFlag = i & 2;
        for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = (old >> k) & 1;
        CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
        CHECK(B(m.buffer.begin() + 4, m.buffer.end()) == kBody);
        CHECK(kBody.size() == 24 + 4 * h.readerSNState.bitmap.size()); }
    // S2. Flags reset to 0, then bit 0 when endiannessFlag, bit 1 when finalFlag; temporary BIGEND when
    // endiannessFlag, LITTLEEND otherwise; one pass equals eight; no other bit is ever set.
    for (int i = 0; i < 4; ++i) {
        SubmsgAcknack_t a = sample(), b = sample();
        a.endiannessFlag = b.endiannessFlag = i & 1; a.finalFlag = b.finalFlag = i & 2;
        Endianness_t ea = LITTLEEND, eb = BIGEND;
        C::acknackFlagStep(&a, &ea); for (int k = 0; k < 8; ++k) C::acknackFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == i && b.SubmessageHeader.flagsOctet() == i && ea == eb);
        CHECK(ea == ((i & 1) ? BIGEND : LITTLEEND));
        SubmsgAcknack_t h = sample(); for (bool& f : h.SubmessageHeader.flags) f = true;
        h.endiannessFlag = i & 1; h.finalFlag = i & 2; CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
        CHECK(m.buffer[1] == i && m.buffer[1] < 4); }
    // S3. The computed flags are stored back into the caller's header.
    { SubmsgAcknack_t h = sample(); h.endiannessFlag = false; h.finalFlag = true;
      for (bool& f : h.SubmessageHeader.flags) f = true;
      CDRMessage_t m; C::createSubmessageAcknack(&m, &h); CHECK(h.SubmessageHeader.flagsOctet() == 2); }
    // S4. Submessage header (caller's id, flags, body length in the output's order) then the body;
    // the output length is set to its position; the result is always true.
    for (int e = 0; e < 2; ++e) {
        SubmsgAcknack_t h = sample(); h.SubmessageHeader.submessageId = 0x42; h.finalFlag = true;
        CDRMessage_t m; m.msg_endian = e ? BIGEND : LITTLEEND; C::addOctet(&m, 0xEE);
        CHECK(C::createSubmessageAcknack(&m, &h));
        CDRMessage_t hdr; hdr.msg_endian = m.msg_endian; C::createSubmessageHeader(&hdr, &h.SubmessageHeader, 32);
        CHECK(m.buffer[0] == 0xEE && m.buffer[1] == 0x42);
        CHECK(B(m.buffer.begin() + 1, m.buffer.begin() + 5) == hdr.buffer);
        CHECK(B(m.buffer.begin() + 5, m.buffer.end()) == kBody);
        CHECK(m.w_pos == 1 + 28 + 4 * 2 && m.length == m.w_pos); }
    // S5. createMessageAcknack: default RTPS header with the GUID prefix, then the submessage built in a
    // fresh big-endian temporary; length = position; always true; the record carries the flags.
    { GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x10 + i);
      SubmsgAcknack_t h = sample(); h.endiannessFlag = false; h.finalFlag = true;
      CDRMessage_t m; m.msg_endian = LITTLEEND; CHECK(C::createMessageAcknack(&m, gp, &h));
      Header_t dh; dh.guidPrefix = gp; CDRMessage_t hb; C::createHeader(&hb, &dh);
      CHECK(B(m.buffer.begin(), m.buffer.begin() + 20) == hb.buffer);
      CHECK(B(m.buffer.begin(), m.buffer.begin() + 4) == B({'R', 'T', 'P', 'S'}) && m.buffer[6] == 0 && m.buffer[7] == 0);
      CHECK(B(m.buffer.begin() + 8, m.buffer.begin() + 20) == B(gp.value.begin(), gp.value.end()));
      CHECK(m.buffer[20] == ACKNACK && m.buffer[21] == 2 && m.buffer[22] == 0 && m.buffer[23] == 32);
      CHECK(B(m.buffer.begin() + 24, m.buffer.end()) == kBody);
      CHECK(m.w_pos == 48 + 4 * 2 && m.length == m.w_pos);
      CHECK(h.SubmessageHeader.flagsOctet() == 2); }
    DONE();
}

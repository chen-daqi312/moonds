// Unit u16b21b206a: one check per HeartbeatSubmessage sentence.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static SubmsgHeartbeat_t sample() {
    SubmsgHeartbeat_t h; h.readerId.value = {{1, 2, 3, 4}}; h.writerId.value = {{5, 6, 7, 8}};
    h.firstSN.high = 0; h.firstSN.low = 1; h.lastSN.high = 0; h.lastSN.low = 9; h.count = 3; return h;
}
int main() {
    // Body in a fresh temporary before any flag: readerId, writerId, firstSN, lastSN, count = 28 octets,
    // in the temporary's initial endianness; the flags never change the body bytes.
    { B ref; for (int i = 0; i < 8; ++i) { SubmsgHeartbeat_t h = sample(); h.endiannessFlag = i & 1; h.finalFlag = i & 2;
        h.livelinessFlag = i & 4; CDRMessage_t m; C::createSubmessageHeartbeat(&m, &h);
        B body(m.buffer.begin() + 4, m.buffer.end()); CHECK(body.size() == 28);
        if (i == 0) ref = body; else CHECK(body == ref); }
      CHECK(ref == B({1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 3})); }
    // Flags reset to 0, then bit 0/1/2 for endianness/final/liveliness; temporary endianness BIGEND when
    // endiannessFlag, LITTLEEND otherwise; one pass equals eight.
    { for (int i = 0; i < 8; ++i) { SubmsgHeartbeat_t a = sample(), b = sample();
        a.endiannessFlag = b.endiannessFlag = i & 1; a.finalFlag = b.finalFlag = i & 2; a.livelinessFlag = b.livelinessFlag = i & 4;
        Endianness_t ea = LITTLEEND, eb = BIGEND;
        C::heartbeatFlagStep(&a, &ea); for (int k = 0; k < 8; ++k) C::heartbeatFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == i && b.SubmessageHeader.flagsOctet() == i && ea == eb);
        CHECK(ea == ((i & 1) ? BIGEND : LITTLEEND)); } }
    { SubmsgHeartbeat_t h = sample(); for (bool& f : h.SubmessageHeader.flags) f = true; h.endiannessFlag = false;
      h.finalFlag = false; h.livelinessFlag = false; CDRMessage_t m; C::createSubmessageHeartbeat(&m, &h);
      CHECK(m.buffer[1] == 0); }
    // The computed flags are stored back into the caller's header.
    { SubmsgHeartbeat_t h = sample(); h.endiannessFlag = true; h.livelinessFlag = true; CDRMessage_t m;
      C::createSubmessageHeartbeat(&m, &h); CHECK(h.SubmessageHeader.flagsOctet() == 5); }
    // Submessage header (caller's id, flags, body length) then the body; length = position; always true.
    { SubmsgHeartbeat_t h = sample(); h.SubmessageHeader.submessageId = 0x33; h.finalFlag = true; CDRMessage_t m;
      CHECK(C::createSubmessageHeartbeat(&m, &h));
      CDRMessage_t hdr; C::createSubmessageHeader(&hdr, &h.SubmessageHeader, 28);
      CHECK(B(m.buffer.begin(), m.buffer.begin() + 4) == hdr.buffer && m.buffer[0] == 0x33);
      CHECK(m.w_pos == 32 && m.length == m.w_pos); }
    // createMessageHeartbeat: default RTPS header with the GUID prefix, big-endian temporary submessage
    // appended, length = position.
    { SubmsgHeartbeat_t h = sample(); GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = octet(0xA0 + i);
      CDRMessage_t m; CHECK(C::createMessageHeartbeat(&m, g, &h));
      CDRMessage_t hd; Header_t H; H.guidPrefix = g; C::createHeader(&hd, &H);
      CHECK(B(m.buffer.begin(), m.buffer.begin() + 20) == hd.buffer);
      CHECK(m.buffer[6] == VENDORID_UNKNOWN.v[0] && m.buffer[7] == VENDORID_UNKNOWN.v[1] && m.buffer[4] == PROTOCOLVERSION.major);
      CHECK(m.buffer[22] == 0 && m.buffer[23] == 28);   // big-endian length in the temporary
      CHECK(m.w_pos == 52 && m.length == 52); }
    DONE();
}

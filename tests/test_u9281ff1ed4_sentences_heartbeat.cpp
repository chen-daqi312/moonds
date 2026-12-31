// Unit u9281ff1ed4 — HeartbeatSubmessage: one check block per "Source semantics" sentence.
#include <vector>
#include "u9281ff1ed4_check.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;

static SubmsgHeartbeat_t hb(bool e, bool f, bool l) {
    SubmsgHeartbeat_t h;
    h.readerId.value = {{0x11, 0x12, 0x13, 0x14}};
    h.writerId.value = {{0x21, 0x22, 0x23, 0x24}};
    h.firstSN.low = 1; h.lastSN.low = 5; h.count = 0x01020304;
    h.endiannessFlag = e; h.finalFlag = f; h.livelinessFlag = l;
    return h;
}
static CDRMessage_t out(SubmsgHeartbeat_t& h) { CDRMessage_t m; C::initCDRMsg(&m, 400); C::createSubmessageHeartbeat(&m, &h); return m; }

int main() {
    // S1: body is always 28 octets.
    { SubmsgHeartbeat_t h = hb(true, false, false); CHECK(out(h).w_pos == 4 + 28); }
    // S2: body octets independent of endiannessFlag.
    { SubmsgHeartbeat_t a = hb(true, true, true), b = hb(false, true, true); CDRMessage_t x = out(a), y = out(b);
      CHECK(std::vector<octet>(x.buffer.begin() + 4, x.buffer.end()) == std::vector<octet>(y.buffer.begin() + 4, y.buffer.end())); }
    // S3: flags reset; bit0=E, bit1=F, bit2=L; nothing above bit 2.
    for (int m = 0; m < 8; ++m) { SubmsgHeartbeat_t h = hb(m & 1, m & 2, m & 4);
        for (int i = 0; i < 8; ++i) h.SubmessageHeader.flags[i] = true;
        CHECK(out(h).buffer[1] == m); }
    // S4: endiannessFlag -> declared endian BIGEND, otherwise LITTLEEND.
    { SubmsgHeartbeat_t h = hb(true, false, false); CHECK(C::computeHeartbeatFlags(&h) == BIGEND); }
    { SubmsgHeartbeat_t h = hb(false, false, false); CHECK(C::computeHeartbeatFlags(&h) == LITTLEEND); }
    // S5: header = caller's submessageId, flags, body length 28.
    { SubmsgHeartbeat_t h = hb(true, true, false); h.SubmessageHeader.submessageId = 0x42; CDRMessage_t m = out(h);
      CHECK(m.buffer[0] == 0x42); CHECK(u9281::be16(m, 2) == 28); }
    // S6: reference capacities give bare headers.
    { SubmsgHeartbeat_t h = hb(true, false, false); CDRMessage_t m; C::initCDRMsg(&m, 4); C::createSubmessageHeartbeat(&m, &h); CHECK(m.w_pos == 4); }
    { SubmsgHeartbeat_t h = hb(true, false, false); CDRMessage_t m; C::initCDRMsg(&m, 20); C::createMessageHeartbeat(&m, u9281::prefix(), &h); CHECK(m.w_pos == 20); }
    // S7: capacity >= 52 gives exactly 52 octets.
    { SubmsgHeartbeat_t h = hb(true, false, false); CDRMessage_t m; C::initCDRMsg(&m, 52);
      CHECK(C::createMessageHeartbeat(&m, u9281::prefix(), &h)); CHECK(m.w_pos == 52); }
    { SubmsgHeartbeat_t h = hb(true, false, false); CDRMessage_t m; C::initCDRMsg(&m, 400);
      CHECK(C::createMessageHeartbeat(&m, u9281::prefix(), &h)); CHECK(m.w_pos == 52); }
    U9281_DONE();
}

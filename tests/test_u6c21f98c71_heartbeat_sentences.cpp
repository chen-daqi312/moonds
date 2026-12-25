// Unit u6c21f98c71 — HeartbeatSubmessage sentences (21 theorems).
// One check block per sentence: fixed body, three flags, declared endianness, reference capacities.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static SubmsgHeartbeat_t hb(int bits) {
    SubmsgHeartbeat_t h;
    h.readerId.value = {{0x31, 0x32, 0x33, 0x34}};
    h.writerId.value = {{0x41, 0x42, 0x43, 0x44}};
    h.firstSN.high = 0; h.firstSN.low = 3u;
    h.lastSN.high  = 1; h.lastSN.low  = 0xFFFFFFFEu;
    h.count        = 0x0A0B0C0D;
    h.endiannessFlag  = bits & 1;
    h.finalFlag       = (bits >> 1) & 1;
    h.livelinessFlag  = (bits >> 2) & 1;
    return h;
}
static const B kBody = {
    0x31, 0x32, 0x33, 0x34, 0x41, 0x42, 0x43, 0x44,
    0, 0, 0, 0, 0, 0, 0, 3,
    0, 0, 0, 1, 0xFF, 0xFF, 0xFF, 0xFE,
    0x0A, 0x0B, 0x0C, 0x0D
};

int main() {
    // body_length: always 28 octets (4+4+8+8+4).
    for (int bits = 0; bits < 8; ++bits) {
        SubmsgHeartbeat_t h = hb(bits); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageHeartbeat(&msg, &h);
        CHECK(msg.w_pos == 4 + 28);
    }
    // body_ids_first: first 8 bytes of body are readerId ++ writerId.
    { SubmsgHeartbeat_t h = hb(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageHeartbeat(&msg, &h);
      CHECK((B(msg.buffer.begin() + 4, msg.buffer.begin() + 8) ==
             B(h.readerId.value.begin(), h.readerId.value.end())));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.begin() + 12) ==
             B(h.writerId.value.begin(), h.writerId.value.end())));
    }
    // body_after_ids: after the two ids come firstSN, lastSN and count.
    { SubmsgHeartbeat_t h = hb(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageHeartbeat(&msg, &h);
      B body(msg.buffer.begin() + 4, msg.buffer.end());
      CHECK(body == kBody);
    }
    // body_endian_free: body bytes do not depend on endiannessFlag.
    for (int bits = 0; bits < 8; ++bits) {
        SubmsgHeartbeat_t h = hb(bits);
        CDRMessage_t m; C::initCDRMsg(&m, 200); C::createSubmessageHeartbeat(&m, &h);
        B body(m.buffer.begin() + 4, m.buffer.end());
        CHECK(body == kBody);
    }
    // flags_value: flagsEFL(E,F,L) = (E?1:0)+(F?2:0)+(L?4:0); values 0..7.
    for (int bits = 0; bits < 8; ++bits) {
        SubmsgHeartbeat_t h = hb(bits); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageHeartbeat(&msg, &h);
        CHECK(msg.buffer[1] == octet(bits));
    }
    // flags_bit0: bit 0 is set exactly when endiannessFlag.
    for (int e = 0; e < 2; ++e) {
        SubmsgHeartbeat_t h = hb(e); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageHeartbeat(&msg, &h);
        CHECK((msg.buffer[1] & 1) == octet(e));
    }
    // flags_bit1: bit 1 is set exactly when finalFlag.
    for (int f = 0; f < 2; ++f) {
        SubmsgHeartbeat_t h = hb(f << 1); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageHeartbeat(&msg, &h);
        CHECK(((msg.buffer[1] >> 1) & 1) == octet(f));
    }
    // flags_bit2: bit 2 is set exactly when livelinessFlag.
    for (int l = 0; l < 2; ++l) {
        SubmsgHeartbeat_t h = hb(l << 2); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageHeartbeat(&msg, &h);
        CHECK(((msg.buffer[1] >> 2) & 1) == octet(l));
    }
    // flags_lt_8: the flags octet is always < 8.
    for (int bits = 0; bits < 8; ++bits) {
        SubmsgHeartbeat_t h = hb(bits); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageHeartbeat(&msg, &h);
        CHECK(msg.buffer[1] < 8);
    }
    // flags_ignore_prior: caller's previous flags are overwritten.
    { SubmsgHeartbeat_t h = hb(0);
      for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = true;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageHeartbeat(&msg, &h);
      CHECK(msg.buffer[1] == 0);
    }
    // flags_loop_idempotent: 8 passes of the flag loop equal 1 pass.
    { for (int bits = 0; bits < 8; ++bits) {
        SubmsgHeartbeat_t a = hb(bits), b = hb(bits);
        Endianness_t ea = LITTLEEND, eb = BIGEND;
        C::heartbeatFlagStep(&a, &ea);
        for (int k = 0; k < 8; ++k) C::heartbeatFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == b.SubmessageHeader.flagsOctet());
        CHECK(ea == eb);
      }
    }
    // declared_endian: endiannessFlag=true -> BIGEND; false -> LITTLEEND.
    for (int e = 0; e < 2; ++e) {
        SubmsgHeartbeat_t h = hb(e);
        Endianness_t decl = LITTLEEND;
        C::heartbeatFlagStep(&h, &decl);
        CHECK(decl == (e ? BIGEND : LITTLEEND));
    }
    // bit0_declares_big: E=true -> bit 0=1 AND body is serialised in BIGEND.
    { SubmsgHeartbeat_t h = hb(1); h.firstSN.low = 0x01020304u;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageHeartbeat(&msg, &h);
      CHECK(msg.buffer[1] & 1);
      CHECK(msg.buffer[4+12] == 0x01 && msg.buffer[4+13] == 0x02 &&
            msg.buffer[4+14] == 0x03 && msg.buffer[4+15] == 0x04);
    }
    // subHeader_id: first byte = caller-supplied submessageId.
    { SubmsgHeartbeat_t h = hb(0); h.SubmessageHeader.submessageId = 0x60;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageHeartbeat(&msg, &h);
      CHECK(msg.buffer[0] == 0x60);
    }
    // subHeader_length_field: bytes 2-3 encode the constant body length 28.
    { SubmsgHeartbeat_t h = hb(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageHeartbeat(&msg, &h);
      uint16_t declared = uint16_t(msg.buffer[2]) * 256 + uint16_t(msg.buffer[3]);
      CHECK(declared == 28);
      CHECK(msg.buffer[2] == 0 && msg.buffer[3] == 28);
    }
    // subHeader_length: submessage header is exactly 4 octets.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh; sh.submessageId = 0x07;
      uint32_t pos0 = m.w_pos; C::createSubmessageHeader(&m, &sh, 28);
      CHECK(m.w_pos - pos0 == 4);
    }
    // createSubmessageRef_truncated: with max_size=4, only the 4-byte header survives.
    { SubmsgHeartbeat_t h = hb(0); CDRMessage_t msg; C::initCDRMsg(&msg, 4);
      C::createSubmessageHeartbeat(&msg, &h);
      CHECK(msg.w_pos == 4);
      CHECK(msg.buffer[0] == SUBMSG_HEARTBEAT);
    }
    // createMessageRef_header_only: with max_size=20, only RTPS header survives.
    { GuidPrefix_t gp; gp.value.fill(0x77); SubmsgHeartbeat_t h = hb(0);
      CDRMessage_t msg; C::initCDRMsg(&msg, 20);
      C::createMessageHeartbeat(&msg, gp, &h);
      CHECK(msg.w_pos == 20);
      CHECK((B(msg.buffer.begin(), msg.buffer.begin() + 4) == B{82, 84, 80, 83}));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.end()) ==
             B(gp.value.begin(), gp.value.end())));
    }
    // createSubmessage_full: with cap >= 32, result = header ++ body (32 total).
    { SubmsgHeartbeat_t h = hb(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageHeartbeat(&msg, &h);
      CHECK(msg.w_pos == 32);
    }
    // createMessage_full: with cap >= 52, result = RTPS header ++ submsg header ++ body.
    { GuidPrefix_t gp; gp.value.fill(0x88); SubmsgHeartbeat_t h = hb(0);
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageHeartbeat(&msg, gp, &h);
      CHECK(msg.w_pos == 52);
      CHECK(msg.buffer[20] == SUBMSG_HEARTBEAT);
    }
    // createMessage_length: a Heartbeat message is always exactly 52 octets.
    { for (int bits = 0; bits < 8; ++bits) {
        GuidPrefix_t gp; SubmsgHeartbeat_t h = hb(bits);
        CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createMessageHeartbeat(&msg, gp, &h);
        CHECK(msg.w_pos == 52);
      }
    }
    DONE();
}

// Unit u6c21f98c71 — AckNackSubmessage sentences (20 theorems).
// One check block per sentence: body, flags/declared endianness, submsg header, reference capacities.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static SubmsgAcknack_t an(uint32_t words) {
    SubmsgAcknack_t h;
    h.readerId.value = {{0x11, 0x12, 0x13, 0x14}};
    h.writerId.value = {{0x21, 0x22, 0x23, 0x24}};
    h.readerSNState.base.high = 0;
    h.readerSNState.base.low = 0x0A0B0C0Du;
    h.readerSNState.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) h.readerSNState.bitmap.push_back(0xB0000000u + i);
    h.count = 0x01020304;
    return h;
}

int main() {
    // body_length: readerId(4)+writerId(4)+base(8)+numBits(4)+bitmap(4*n)+count(4) = 24+4*n.
    for (uint32_t n = 0; n < 4; ++n) {
        SubmsgAcknack_t h = an(n); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageAcknack(&msg, &h);
        CHECK(msg.w_pos == 4 + 24 + 4 * n);
    }
    // body_ids_first: first 8 bytes of body are readerId ++ writerId.
    { SubmsgAcknack_t h = an(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageAcknack(&msg, &h);
      CHECK((B(msg.buffer.begin() + 4, msg.buffer.begin() + 8) ==
             B(h.readerId.value.begin(), h.readerId.value.end())));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.begin() + 12) ==
             B(h.writerId.value.begin(), h.writerId.value.end())));
    }
    // body_count_last: last 4 bytes of body are count (big-endian for a fresh BIGEND temp).
    { SubmsgAcknack_t h = an(0); h.count = 0x01020304; CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageAcknack(&msg, &h);
      B last4(msg.buffer.end() - 4, msg.buffer.end());
      CHECK((last4 == B{0x01, 0x02, 0x03, 0x04}));
    }
    // body_endian_free: body bytes do not depend on endiannessFlag.
    { for (int e = 0; e < 2; ++e) {
        SubmsgAcknack_t h = an(1); h.endiannessFlag = e;
        CDRMessage_t m; C::initCDRMsg(&m, 200); C::createSubmessageAcknack(&m, &h);
        B body0(m.buffer.begin() + 4, m.buffer.end());
        h.endiannessFlag = !e;
        CDRMessage_t m2; C::initCDRMsg(&m2, 200); C::createSubmessageAcknack(&m2, &h);
        B body1(m2.buffer.begin() + 4, m2.buffer.end());
        CHECK(body0 == body1);
      }
    }
    // flags_value: flagsEF(E,F) = (E?1:0) + (F?2:0); values are 0,1,2,3.
    for (int i = 0; i < 4; ++i) {
        SubmsgAcknack_t h = an(0); h.endiannessFlag = i & 1; h.finalFlag = (i >> 1) & 1;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
        CHECK(msg.buffer[1] == octet(i));
    }
    // flags_bit0: bit 0 is set exactly when endiannessFlag.
    for (int e = 0; e < 2; ++e) {
        SubmsgAcknack_t h = an(0); h.endiannessFlag = e; h.finalFlag = false;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
        CHECK((msg.buffer[1] & 1) == octet(e));
    }
    // flags_bit1: bit 1 is set exactly when finalFlag.
    for (int f = 0; f < 2; ++f) {
        SubmsgAcknack_t h = an(0); h.endiannessFlag = false; h.finalFlag = f;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
        CHECK(((msg.buffer[1] >> 1) & 1) == octet(f));
    }
    // flags_lt_4: the flags octet is always < 4.
    for (int i = 0; i < 4; ++i) {
        SubmsgAcknack_t h = an(0); h.endiannessFlag = i & 1; h.finalFlag = (i >> 1) & 1;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
        CHECK(msg.buffer[1] < 4);
    }
    // flags_ignore_prior: caller's previous flags are overwritten.
    { SubmsgAcknack_t h = an(0); h.endiannessFlag = true; h.finalFlag = false;
      for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = true;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
      CHECK(msg.buffer[1] == 1);
    }
    // flags_loop_idempotent: 8 passes of the flag loop equal 1 pass.
    { for (int i = 0; i < 4; ++i) {
        SubmsgAcknack_t a = an(0), b = an(0);
        a.endiannessFlag = b.endiannessFlag = i & 1;
        a.finalFlag = b.finalFlag = (i >> 1) & 1;
        Endianness_t ea = LITTLEEND, eb = BIGEND;
        C::acknackFlagStep(&a, &ea);
        for (int k = 0; k < 8; ++k) C::acknackFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == b.SubmessageHeader.flagsOctet());
        CHECK(ea == eb);
      }
    }
    // declared_endian: endiannessFlag=true -> BIGEND; false -> LITTLEEND (opposite of receiver).
    for (int e = 0; e < 2; ++e) {
        SubmsgAcknack_t h = an(0); h.endiannessFlag = e;
        Endianness_t decl = LITTLEEND;
        C::acknackFlagStep(&h, &decl);
        CHECK(decl == (e ? BIGEND : LITTLEEND));
    }
    // bit0_declares_big: E=true -> bit 0=1 AND body is serialised in BIGEND.
    { SubmsgAcknack_t h = an(0); h.endiannessFlag = true;
      h.readerSNState.base.low = 0x01020304u;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
      CHECK(msg.buffer[1] & 1);
      CHECK(msg.buffer[4+12] == 0x01 && msg.buffer[4+13] == 0x02 &&
            msg.buffer[4+14] == 0x03 && msg.buffer[4+15] == 0x04);
    }
    // subHeader_id: first byte = caller-supplied submessageId.
    { SubmsgAcknack_t h = an(0); h.SubmessageHeader.submessageId = 0x42;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageAcknack(&msg, &h);
      CHECK(msg.buffer[0] == 0x42);
    }
    // subHeader_length_field: bytes 2-3 encode the body length.
    { SubmsgAcknack_t h = an(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageAcknack(&msg, &h);
      uint16_t declared = uint16_t(msg.buffer[2]) * 256 + uint16_t(msg.buffer[3]);
      CHECK(declared == msg.w_pos - 4);
    }
    // subHeader_length: the submessage header is exactly 4 octets.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh; sh.submessageId = 0x06;
      uint32_t pos0 = m.w_pos; C::createSubmessageHeader(&m, &sh, 24);
      CHECK(m.w_pos - pos0 == 4);
    }
    // createSubmessageRef_truncated: with max_size=4, only the 4-byte header survives.
    { SubmsgAcknack_t h = an(0); CDRMessage_t msg; C::initCDRMsg(&msg, 4);
      C::createSubmessageAcknack(&msg, &h);
      CHECK(msg.w_pos == 4);
      CHECK(msg.buffer[0] == SUBMSG_ACKNACK);
    }
    // createMessageRef_header_only: with max_size=20, only RTPS header survives.
    { GuidPrefix_t gp; gp.value.fill(0x55); SubmsgAcknack_t h = an(0);
      CDRMessage_t msg; C::initCDRMsg(&msg, 20);
      C::createMessageAcknack(&msg, gp, &h);
      CHECK(msg.w_pos == 20);
      CHECK((B(msg.buffer.begin(), msg.buffer.begin() + 4) == B{82, 84, 80, 83}));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.end()) ==
             B(gp.value.begin(), gp.value.end())));
    }
    // createSubmessage_full: with cap >= 4+body, result = header ++ body.
    { SubmsgAcknack_t h = an(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageAcknack(&msg, &h);
      CHECK(msg.w_pos == 28);
    }
    // createMessage_full: with cap >= 24+body, result = RTPS header ++ submsg header ++ body.
    { GuidPrefix_t gp; gp.value.fill(0x66); SubmsgAcknack_t h = an(0);
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageAcknack(&msg, gp, &h);
      CHECK(msg.w_pos == 48);
      CHECK(msg.buffer[20] == SUBMSG_ACKNACK);
    }
    // createMessage_length: for n bitmap words, 48 + 4*n octets (20+4+24+4*n).
    for (uint32_t n = 0; n < 3; ++n) {
        GuidPrefix_t gp; SubmsgAcknack_t h = an(n);
        CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createMessageAcknack(&msg, gp, &h);
        CHECK(msg.w_pos == 48 + 4 * n);
    }
    DONE();
}

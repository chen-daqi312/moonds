// Unit u6c21f98c71 — GapSubmessage sentences (19 theorems).
// One check block per sentence: body, single endianness flag, submsg header, reference capacities.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static SubmsgGap_t gap(uint32_t words) {
    SubmsgGap_t h;
    h.readerId.value = {{0x11, 0x12, 0x13, 0x14}};
    h.writerId.value = {{0x21, 0x22, 0x23, 0x24}};
    h.gapStart.high = 0x01020304; h.gapStart.low = 0x05060708u;
    h.gapList.base.high = 0; h.gapList.base.low = 0x0A0B0C0Du;
    h.gapList.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) h.gapList.bitmap.push_back(0xC0000000u + i);
    return h;
}

int main() {
    // body_length: readerId(4)+writerId(4)+gapStart(8)+base(8)+numBits(4)+bitmap(4*n) = 28+4*n.
    for (uint32_t n = 0; n < 4; ++n) {
        SubmsgGap_t h = gap(n); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createSubmessageGap(&msg, &h);
        CHECK(msg.w_pos == 4 + 28 + 4 * n);
    }
    // body_ids_first: first 8 bytes of body are readerId ++ writerId.
    { SubmsgGap_t h = gap(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageGap(&msg, &h);
      CHECK((B(msg.buffer.begin() + 4, msg.buffer.begin() + 8) ==
             B(h.readerId.value.begin(), h.readerId.value.end())));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.begin() + 12) ==
             B(h.writerId.value.begin(), h.writerId.value.end())));
    }
    // body_after_ids: after the two ids come gapStart then gapList.
    { SubmsgGap_t h = gap(0); h.gapStart.high = 0; h.gapStart.low = 0x01020304u;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
      CHECK(msg.buffer[4+8] == 0 && msg.buffer[4+9] == 0 && msg.buffer[4+10] == 0 && msg.buffer[4+11] == 0);
      CHECK(msg.buffer[4+12] == 0x01 && msg.buffer[4+13] == 0x02 &&
            msg.buffer[4+14] == 0x03 && msg.buffer[4+15] == 0x04);
    }
    // body_endian_free: body bytes do not depend on endiannessFlag.
    { for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = gap(1); h.endiannessFlag = e;
        CDRMessage_t m; C::initCDRMsg(&m, 200); C::createSubmessageGap(&m, &h);
        B body0(m.buffer.begin() + 4, m.buffer.end());
        h.endiannessFlag = !e;
        CDRMessage_t m2; C::initCDRMsg(&m2, 200); C::createSubmessageGap(&m2, &h);
        B body1(m2.buffer.begin() + 4, m2.buffer.end());
        CHECK(body0 == body1);
      }
    }
    // flags_value: flagsE(E) = (E?1:0); values are 0 or 1 only.
    for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = gap(0); h.endiannessFlag = e;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
        CHECK(msg.buffer[1] == octet(e));
    }
    // flags_bit0: bit 0 is set exactly when endiannessFlag.
    for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = gap(0); h.endiannessFlag = e;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
        CHECK((msg.buffer[1] & 1) == octet(e));
    }
    // flags_lt_2: the flags octet is always < 2 (Gap has no bit above bit 0).
    for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = gap(0); h.endiannessFlag = e;
        CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
        CHECK(msg.buffer[1] < 2);
    }
    // flags_ignore_prior: caller's previous flags are overwritten.
    { SubmsgGap_t h = gap(0); h.endiannessFlag = false;
      for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = true;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
      CHECK(msg.buffer[1] == 0);
    }
    // flags_loop_idempotent: 8 passes of the flag loop equal 1 pass.
    { for (int e = 0; e < 2; ++e) {
        SubmsgGap_t a = gap(0), b = gap(0);
        a.endiannessFlag = b.endiannessFlag = e;
        Endianness_t ea = LITTLEEND, eb = BIGEND;
        C::gapFlagStep(&a, &ea);
        for (int k = 0; k < 8; ++k) C::gapFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet() == b.SubmessageHeader.flagsOctet());
        CHECK(ea == eb);
      }
    }
    // declared_endian: endiannessFlag=true -> BIGEND; false -> LITTLEEND.
    for (int e = 0; e < 2; ++e) {
        SubmsgGap_t h = gap(0); h.endiannessFlag = e;
        Endianness_t decl = LITTLEEND;
        C::gapFlagStep(&h, &decl);
        CHECK(decl == (e ? BIGEND : LITTLEEND));
    }
    // bit0_declares_big: E=true -> bit 0=1 AND body is serialised in BIGEND.
    { SubmsgGap_t h = gap(0); h.endiannessFlag = true;
      h.gapStart.high = 0; h.gapStart.low = 0x01020304u;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
      CHECK(msg.buffer[1] & 1);
      CHECK(msg.buffer[4+12] == 0x01 && msg.buffer[4+13] == 0x02 &&
            msg.buffer[4+14] == 0x03 && msg.buffer[4+15] == 0x04);
    }
    // subHeader_id: first byte = caller-supplied submessageId.
    { SubmsgGap_t h = gap(0); h.SubmessageHeader.submessageId = 0x50;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200); C::createSubmessageGap(&msg, &h);
      CHECK(msg.buffer[0] == 0x50);
    }
    // subHeader_length_field: bytes 2-3 encode the body length.
    { SubmsgGap_t h = gap(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageGap(&msg, &h);
      uint16_t declared = uint16_t(msg.buffer[2]) * 256 + uint16_t(msg.buffer[3]);
      CHECK(declared == msg.w_pos - 4);
    }
    // subHeader_length: the submessage header is exactly 4 octets.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh; sh.submessageId = 0x08;
      uint32_t pos0 = m.w_pos; C::createSubmessageHeader(&m, &sh, 28);
      CHECK(m.w_pos - pos0 == 4);
    }
    // createSubmessageRef_truncated: with max_size=4, only the 4-byte header survives.
    { SubmsgGap_t h = gap(0); CDRMessage_t msg; C::initCDRMsg(&msg, 4);
      C::createSubmessageGap(&msg, &h);
      CHECK(msg.w_pos == 4);
      CHECK(msg.buffer[0] == SUBMSG_GAP);
    }
    // createMessageRef_header_only: with max_size=20, only RTPS header survives.
    { GuidPrefix_t gp; gp.value.fill(0x44); SubmsgGap_t h = gap(0);
      CDRMessage_t msg; C::initCDRMsg(&msg, 20);
      C::createMessageGap(&msg, gp, &h);
      CHECK(msg.w_pos == 20);
      CHECK((B(msg.buffer.begin(), msg.buffer.begin() + 4) == B{82, 84, 80, 83}));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.end()) ==
             B(gp.value.begin(), gp.value.end())));
    }
    // createSubmessage_full: with cap >= 4+body, result = header ++ body.
    { SubmsgGap_t h = gap(0); CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createSubmessageGap(&msg, &h);
      CHECK(msg.w_pos == 32);
    }
    // createMessage_full: with cap >= 24+body, result = RTPS header ++ submsg header ++ body.
    { GuidPrefix_t gp; gp.value.fill(0x55); SubmsgGap_t h = gap(0);
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageGap(&msg, gp, &h);
      CHECK(msg.w_pos == 52);
      CHECK(msg.buffer[20] == SUBMSG_GAP);
    }
    // createMessage_length: for n bitmap words, 52 + 4*n octets (20+4+28+4*n).
    for (uint32_t n = 0; n < 3; ++n) {
        GuidPrefix_t gp; SubmsgGap_t h = gap(n);
        CDRMessage_t msg; C::initCDRMsg(&msg, 200);
        C::createMessageGap(&msg, gp, &h);
        CHECK(msg.w_pos == 52 + 4 * n);
    }
    DONE();
}

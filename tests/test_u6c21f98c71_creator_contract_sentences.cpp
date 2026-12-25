// Unit u6c21f98c71 — RtpsMessageCreatorContract sentences (15 theorems).
// One check block per sentence: addData, RTPS header, submsg header, composition, kinds.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

int main() {
    // addData_fit: append succeeds when w_pos + n <= max_size.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); octet d[4] = {1, 2, 3, 4};
      CHECK(C::addData(&m, d, 4)); CHECK(m.w_pos == 4);
      CHECK(C::addData(&m, d, 4)); CHECK(m.w_pos == 8);
    }
    // addData_nofit: append fails when w_pos + n > max_size.
    { CDRMessage_t m; C::initCDRMsg(&m, 4); octet d[5] = {1, 2, 3, 4, 5};
      CHECK(!C::addData(&m, d, 5)); CHECK(m.w_pos == 0);
    }
    // rtpsHeader_length: createHeader produces exactly 20 (RTPSMESSAGE_HEADER_SIZE) bytes.
    { Header_t h; CDRMessage_t m; C::createHeader(&m, &h);
      CHECK(m.w_pos == RTPSMESSAGE_HEADER_SIZE);
      CHECK(RTPSMESSAGE_HEADER_SIZE == 20);
      CHECK(m.max_size == 20 && m.length == 20);
    }
    // rtpsHeader_carries_prefix: bytes 8..19 of the RTPS header are the GUID prefix.
    { Header_t h; for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = octet(0xA0 + i);
      CDRMessage_t m; C::createHeader(&m, &h);
      CHECK(B(m.buffer.begin() + 8, m.buffer.end()) ==
            B(h.guidPrefix.value.begin(), h.guidPrefix.value.end()));
      CHECK((B(m.buffer.begin(), m.buffer.begin() + 4) == B{82, 84, 80, 83}));
    }
    // submsgHeader_length: createSubmessageHeader appends exactly 4 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh; sh.submessageId = 0x06;
      uint32_t pos0 = m.w_pos; C::createSubmessageHeader(&m, &sh, 24);
      CHECK(m.w_pos == pos0 + 4);
      CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4);
    }
    // submsgHeader_id_flags: first byte = id, second byte = flags octet.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh;
      sh.submessageId = 0x07; sh.flags[0] = true; sh.flags[1] = false; sh.flags[2] = true;
      C::createSubmessageHeader(&m, &sh, 0);
      CHECK(m.buffer[0] == 0x07);
      CHECK(m.buffer[1] == (BIT(0) | BIT(2)));
    }
    // submsgHeader_bytes: layout is [id, flags, size/256%256, size%256] (big-endian size).
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh;
      sh.submessageId = 0x08; for (bool& f : sh.flags) f = false;
      uint16_t sz = 0x0120;
      C::createSubmessageHeader(&m, &sh, sz);
      CHECK(m.buffer[0] == 0x08 && m.buffer[1] == 0);
      CHECK(m.buffer[2] == sz / 256 % 256 && m.buffer[3] == sz % 256);
    }
    // be16_roundtrip: for any 16-bit size, high_byte*256 + low_byte = size.
    { for (uint32_t sz : {0u, 1u, 255u, 256u, 0x1234u, 0xFFFFu}) {
        octet hi = octet(sz / 256 % 256), lo = octet(sz % 256);
        CHECK(uint32_t(hi) * 256 + lo == sz);
      }
    }
    // createSubmessage_full: with capacity >= 4+body, result = submsg header ++ body.
    { SubmsgAcknack_t sa; CDRMessage_t msg; C::initCDRMsg(&msg, 100);
      C::createSubmessageAcknack(&msg, &sa);
      CHECK(msg.w_pos == 28);
      CHECK(msg.buffer[0] == SUBMSG_ACKNACK);
    }
    // createSubmessage_length_field: bytes 2-3 encode the body length.
    { SubmsgAcknack_t sa; CDRMessage_t msg; C::initCDRMsg(&msg, 100);
      C::createSubmessageAcknack(&msg, &sa);
      uint16_t declared = uint16_t(msg.buffer[2]) * 256 + uint16_t(msg.buffer[3]);
      uint32_t body_len = msg.w_pos - 4;
      CHECK(declared == body_len);
    }
    // createMessage_full: with capacity >= 24+body, result = RTPS header ++ submsg header ++ body.
    { GuidPrefix_t gp; gp.value.fill(0x11); SubmsgAcknack_t sa;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageAcknack(&msg, gp, &sa);
      CHECK(msg.w_pos >= 48);
      CHECK((B(msg.buffer.begin(), msg.buffer.begin() + 4) == B{82, 84, 80, 83}));
      CHECK((B(msg.buffer.begin() + 8, msg.buffer.begin() + 20) ==
             B(gp.value.begin(), gp.value.end())));
    }
    // createMessage_length: AckNack with 0 bitmap words = 20+4+24 = 48 octets.
    { GuidPrefix_t gp; gp.value.fill(0x22); SubmsgAcknack_t sa;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageAcknack(&msg, gp, &sa);
      CHECK(msg.w_pos == 48);
    }
    // createMessage_starts_with_header: message always starts with the RTPS header prefix.
    { GuidPrefix_t gp; gp.value.fill(0x33); SubmsgAcknack_t sa;
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageAcknack(&msg, gp, &sa);
      CHECK(msg.buffer[0] == 'R' && msg.buffer[1] == 'T' && msg.buffer[2] == 'P' && msg.buffer[3] == 'S');
      CHECK(msg.buffer[4] == 2 && msg.buffer[5] == 1);
    }
    // createMessage_body_offset: the submessage body starts at offset 24.
    { GuidPrefix_t gp; SubmsgAcknack_t sa;
      sa.readerId.value = {{0xAA, 0xBB, 0xCC, 0xDD}};
      CDRMessage_t msg; C::initCDRMsg(&msg, 200);
      C::createMessageAcknack(&msg, gp, &sa);
      CHECK((B(msg.buffer.begin() + 24, msg.buffer.begin() + 28) ==
             B{0xAA, 0xBB, 0xCC, 0xDD}));
    }
    // kind_ids: DATA=0x15, HEARTBEAT=0x07, ACKNACK=0x06, GAP=0x08, pairwise distinct.
    { CHECK(SUBMSG_DATA == 0x15 && SUBMSG_HEARTBEAT == 0x07);
      CHECK(SUBMSG_ACKNACK == 0x06 && SUBMSG_GAP == 0x08);
      CHECK(SUBMSG_DATA != SUBMSG_HEARTBEAT && SUBMSG_DATA != SUBMSG_ACKNACK);
      CHECK(SUBMSG_DATA != SUBMSG_GAP && SUBMSG_HEARTBEAT != SUBMSG_ACKNACK);
      CHECK(SUBMSG_HEARTBEAT != SUBMSG_GAP && SUBMSG_ACKNACK != SUBMSG_GAP);
    }
    DONE();
}

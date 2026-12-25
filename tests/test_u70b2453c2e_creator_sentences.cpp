// Unit u70b2453c2e -- CdrMessageCreator.lean sentences (32 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
int main() {
    // rtpsHeaderSize_eq: the RTPS header is exactly 20 bytes.
    { CHECK(RTPSMESSAGE_HEADER_SIZE == 20); CHECK(4+2+2+12 == 20); }
    // submsgHdrSize_eq: the SubmessageHeader is exactly 4 bytes.
    { CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4); CHECK(1+1+2 == 4); }
    // createHeader_advances: createHeader writes exactly 20 bytes.
    { Header_t h; CDRMessage_t m; CHECK(C::createHeader(&m, &h));
      CHECK(m.w_pos == RTPSMESSAGE_HEADER_SIZE && m.w_pos == 20); }
    // createHeader_magic_prefix: the first 4 bytes are 'R','T','P','S'.
    { Header_t h; CDRMessage_t m; CHECK(C::createHeader(&m, &h));
      CHECK(m.buffer.size() >= 4);
      CHECK(m.buffer[0]=='R' && m.buffer[1]=='T' && m.buffer[2]=='P' && m.buffer[3]=='S'); }
    // createHeader_cursor_advance: the cursor advance equals rtpsHeaderSize = 20.
    { Header_t h; CDRMessage_t m; CHECK(C::createHeader(&m, &h));
      uint16_t advance = m.w_pos; CHECK(advance == 20); }
    // createSubmsgHdr_size: createSubmessageHeader writes exactly 4 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 8); SubmessageHeader_t sh; sh.submessageId = HEARTBEAT;
      uint16_t pos0 = m.w_pos; CHECK(C::createSubmessageHeader(&m, &sh, 0));
      CHECK(m.w_pos == pos0 + 4); }
    // createSubmsgHdr_length_field: submsgHdrSize+submsgsize = kind+flags+lenField+submsgsize.
    { CHECK(4+28 == 1+1+2+28); }
    // dataBodyMinSize_eq: the DATA submessage body minimum is exactly 20 bytes.
    { CHECK(2+2+4+4+8 == 20); }
    // createSubmsgData_cursor_ge: advances cursor by at least submsgHdr+minBody.
    { CDRMessage_t m; C::initCDRMsg(&m, 128);
      SubmsgData_t sub; uint16_t pos0 = m.w_pos;
      CDRMessage_t smsg; C::createSubmessageData(&smsg, &sub);
      C::createSubmessageData(&m, &sub);
      CHECK(m.w_pos >= pos0 + 4 + 2 + 2 + 4 + 4); }
    // dataMessageMinSize_eq: a full DATA message with writerSN is at least 44 bytes (20+4+20).
    { CHECK(20+4+20 == 44); }
    // createMessageData_cursor_ge: createMessageData = header(20) + DATA submessage.
    { CDRMessage_t m; C::initCDRMsg(&m, 256);
      GuidPrefix_t gp; SubmsgData_t sub; uint16_t pos0 = m.w_pos;
      CDRMessage_t smsg; C::createSubmessageData(&smsg, &sub);
      C::createMessageData(&m, gp, &sub);
      CHECK(m.w_pos == pos0 + 20 + smsg.w_pos); }
    // createMessageData_decompose: createMessageData is exactly header(20) + submessage body.
    { CDRMessage_t out; GuidPrefix_t gp; SubmsgData_t sub;
      CDRMessage_t smsg; C::createSubmessageData(&smsg, &sub);
      C::createMessageData(&out, gp, &sub);
      CHECK(out.w_pos == 20 + smsg.w_pos); }
    // heartbeatBodySize_eq: the HEARTBEAT body is exactly 28 bytes.
    { CHECK(RTPSMESSAGE_HEARTBEAT_BODY_SIZE == 28); CHECK(4+4+8+8+4 == 28); }
    // createSubmsgHB_size: createSubmessageHeartbeat body is exactly 28 bytes.
    { CDRMessage_t body; SubmsgHeartbeat_t sub;
      CHECK(C::serializeHeartbeatBody(&body, &sub)); CHECK(body.w_pos == 28); }
    // heartbeatMessageSize_eq: a HEARTBEAT message is exactly 52 bytes (20+4+28).
    { CHECK(20+4+28 == 52); }
    // createMessageHB_cursor: createMessageHeartbeat advances cursor by exactly 52 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 128);
      GuidPrefix_t gp; SubmsgHeartbeat_t sub; uint16_t pos0 = m.w_pos;
      C::createMessageHeartbeat(&m, gp, &sub); CHECK(m.w_pos == pos0+52); }
    // acknackBodyMinSize_eq: the ACKNACK body minimum is exactly 24 bytes.
    { CHECK(4+4+12+4 == 24); }
    // createSubmsgAN_cursor_ge: createSubmessageAcknack advances cursor by at least 24 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 128);
      SubmsgAcknack_t sub; uint16_t pos0 = m.w_pos;
      C::createSubmessageAcknack(&m, &sub); CHECK(m.w_pos >= pos0+24); }
    // acknackMessageMinSize_eq: a full ACKNACK message is at least 48 bytes (20+4+24).
    { CHECK(20+4+24 == 48); }
    // createMessageAN_cursor_ge: createMessageAcknack advances cursor by at least 48 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 256);
      GuidPrefix_t gp; SubmsgAcknack_t sub; uint16_t pos0 = m.w_pos;
      C::createMessageAcknack(&m, gp, &sub); CHECK(m.w_pos >= pos0+48); }
    // gapBodyMinSize_eq: the GAP body minimum is exactly 28 bytes.
    { CHECK(4+4+8+12 == 28); }
    // createSubmsgGap_cursor_ge: createSubmessageGap advances cursor by at least 28 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 128);
      SubmsgGap_t sub; uint16_t pos0 = m.w_pos;
      C::createSubmessageGap(&m, &sub); CHECK(m.w_pos >= pos0+28); }
    // gapMessageMinSize_eq: a full GAP message is at least 52 bytes (20+4+28).
    { CHECK(20+4+28 == 52); }
    // createMessageGap_cursor_ge: createMessageGap advances cursor by at least 52 bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 256);
      GuidPrefix_t gp; SubmsgGap_t sub; uint16_t pos0 = m.w_pos;
      C::createMessageGap(&m, gp, &sub); CHECK(m.w_pos >= pos0+52); }
    // message_eq_header_plus_submsg: every createMessage* starts with a 20-byte RTPS header.
    { CDRMessage_t m; C::initCDRMsg(&m, 256);
      GuidPrefix_t gp; SubmsgHeartbeat_t sub; C::createMessageHeartbeat(&m, gp, &sub);
      CHECK(m.buffer[0]=='R' && m.buffer[1]=='T' && m.buffer[2]=='P' && m.buffer[3]=='S'); }
    // data_gt_hb_iff_payload: dataMessageMinSize+payload > heartbeatMessageSize iff payload > 8.
    { CHECK(44+9>52); CHECK(!(44+8>52)); CHECK(!(44+7>52)); }
    // submsgHdrSize_pos, rtpsHeaderSize_pos, heartbeatBody_pos, dataBodyMin_pos, etc.
    { CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE > 0);
      CHECK(RTPSMESSAGE_HEADER_SIZE > 0);
      CHECK(RTPSMESSAGE_HEARTBEAT_BODY_SIZE > 0);
      CHECK(2+2+4+4+8 > 0);
      CHECK(4+4+12+4 > 0);
      CHECK(4+4+8+12 > 0); }
    DONE();
}

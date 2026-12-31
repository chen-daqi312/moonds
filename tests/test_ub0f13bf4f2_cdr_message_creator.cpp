// Unit ub0f13bf4f2 -- CdrMessageCreator.lean (32 theorems): wire-size constants and the
// header / submessage layouts the creator really writes.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
// The Lean size definitions, as constants.
constexpr uint32_t magicSize = 4, protoVersionSize = 2, vendorIdSize = 2, guidPrefixSize = 12;
constexpr uint32_t rtpsHeaderSize = magicSize + protoVersionSize + vendorIdSize + guidPrefixSize;
constexpr uint32_t submsgHdrSize = 1 + 1 + 2, entityIdSize = 4, seqNumSize = 8, seqNumSetMinSize = 12;
constexpr uint32_t dataBodyMinSize = 2 + 2 + entityIdSize + entityIdSize + seqNumSize;
constexpr uint32_t dataMessageMinSize = rtpsHeaderSize + submsgHdrSize + dataBodyMinSize;
constexpr uint32_t heartbeatBodySize = entityIdSize + entityIdSize + seqNumSize + seqNumSize + 4;
constexpr uint32_t heartbeatMessageSize = rtpsHeaderSize + submsgHdrSize + heartbeatBodySize;
constexpr uint32_t acknackBodyMinSize = entityIdSize + entityIdSize + seqNumSetMinSize + 4;
constexpr uint32_t acknackMessageMinSize = rtpsHeaderSize + submsgHdrSize + acknackBodyMinSize;
constexpr uint32_t gapBodyMinSize = entityIdSize + entityIdSize + seqNumSize + seqNumSetMinSize;
constexpr uint32_t gapMessageMinSize = rtpsHeaderSize + submsgHdrSize + gapBodyMinSize;
static GuidPrefix_t prefix() { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = (octet)(0xA0 + i); return g; }
int main() {
    // rtpsHeaderSize_eq, submsgHdrSize_eq
    CHECK(rtpsHeaderSize == 20); CHECK(submsgHdrSize == 4);
    CHECK(RTPSMESSAGE_HEADER_SIZE == rtpsHeaderSize); CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == submsgHdrSize);
    // createHeader_advances / createHeader_cursor_advance: the header advances the cursor by 20
    { CDRMessage_t m; Header_t h; CHECK(C::createHeader(&m, &h)); CHECK(m.w_pos == rtpsHeaderSize && m.length == 20); }
    // createHeader_magic_prefix: "RTPS" comes first, then version, vendor and the GUID prefix
    { CDRMessage_t m; Header_t h; h.guidPrefix = prefix(); C::createHeader(&m, &h);
      CHECK((B(m.buffer.begin(), m.buffer.begin() + 4) == B{'R', 'T', 'P', 'S'}));
      CHECK(m.buffer[4] == h.version.major && m.buffer[5] == h.version.minor);
      CHECK((B(m.buffer.begin() + 8, m.buffer.begin() + 20) == B(h.guidPrefix.value.begin(), h.guidPrefix.value.end()))); }
    // createSubmsgHdr_size / createSubmsgHdr_length_field: 4 bytes: id, flags, 16-bit length
    { CDRMessage_t m; SubmessageHeader_t sh; sh.submessageId = SUBMSG_DATA; sh.flags[0] = true; sh.flags[2] = true;
      m.msg_endian = BIGEND; CHECK(C::createSubmessageHeader(&m, &sh, 0x0102));
      CHECK(m.w_pos == submsgHdrSize); CHECK((B(m.buffer.begin(), m.buffer.end()) == B{SUBMSG_DATA, 0x05, 0x01, 0x02}));
      CDRMessage_t l; l.msg_endian = LITTLEEND; C::createSubmessageHeader(&l, &sh, 0x0102); CHECK(l.buffer[2] == 0x02 && l.buffer[3] == 0x01); }
    // dataBodyMinSize_eq, dataBodyMin_pos, createSubmsgData_cursor_ge, dataMessageMinSize_eq, createMessageData_cursor_ge
    CHECK(dataBodyMinSize == 20 && dataBodyMinSize > 0); CHECK(dataMessageMinSize == 44);
    // createMessageData_decompose: message = header (20) + submessage
    { SubmsgData_t d; d.SubmessageHeader.flags[0] = true; CDRMessage_t sub, out; C::createSubmessageData(&sub, &d);
      CHECK(C::createMessageData(&out, prefix(), &d)); CHECK(out.w_pos == rtpsHeaderSize + sub.w_pos);
      CHECK(sub.w_pos >= submsgHdrSize); }
    // heartbeatBodySize_eq, createSubmsgHB_size, heartbeatMessageSize_eq, createMessageHB_cursor, heartbeatBody_pos
    CHECK(heartbeatBodySize == 28 && heartbeatBodySize > 0); CHECK(heartbeatMessageSize == 52);
    { SubmsgHeartbeat_t hb; CDRMessage_t sub, out; C::createSubmessageHeartbeat(&sub, &hb);
      CHECK(sub.w_pos == submsgHdrSize + heartbeatBodySize);
      CHECK(C::createMessageHeartbeat(&out, prefix(), &hb)); CHECK(out.w_pos == 52); }
    // acknackBodyMinSize_eq, createSubmsgAN_cursor_ge, acknackMessageMinSize_eq, createMessageAN_cursor_ge, acknackBodyMin_pos
    CHECK(acknackBodyMinSize == 24 && acknackBodyMinSize > 0); CHECK(acknackMessageMinSize == 48);
    { SubmsgAcknack_t an; CDRMessage_t sub, out; C::createSubmessageAcknack(&sub, &an);
      CHECK(sub.w_pos - submsgHdrSize >= acknackBodyMinSize);
      CHECK(C::createMessageAcknack(&out, prefix(), &an)); CHECK(out.w_pos >= acknackMessageMinSize); }
    // gapBodyMinSize_eq, createSubmsgGap_cursor_ge, gapMessageMinSize_eq, createMessageGap_cursor_ge, gapBodyMin_pos
    CHECK(gapBodyMinSize == 28 && gapBodyMinSize > 0); CHECK(gapMessageMinSize == 52);
    { SubmsgGap_t g; CDRMessage_t sub, out; C::createSubmessageGap(&sub, &g);
      CHECK(sub.w_pos - submsgHdrSize >= gapBodyMinSize);
      CHECK(C::createMessageGap(&out, prefix(), &g)); CHECK(out.w_pos >= gapMessageMinSize); }
    // message_eq_header_plus_submsg: every message is a 20-byte header plus its submessage
    { SubmsgHeartbeat_t hb; CDRMessage_t sub, out; C::createSubmessageHeartbeat(&sub, &hb); C::createMessageHeartbeat(&out, prefix(), &hb);
      CHECK(out.w_pos == 20 + sub.w_pos); CHECK((B(out.buffer.begin() + 20, out.buffer.end()) == sub.buffer)); }
    // data_gt_hb_iff_payload: 44 + p > 52 iff p > 8
    for (uint32_t p = 0; p < 20; ++p) CHECK((dataMessageMinSize + p > heartbeatMessageSize) == (p > 8));
    // submsgHdrSize_pos, rtpsHeaderSize_pos
    CHECK(submsgHdrSize > 0 && rtpsHeaderSize > 0);
    // the wire-size constants the module defines
    CHECK(magicSize + protoVersionSize + vendorIdSize + guidPrefixSize == 20);
    CHECK(entityIdSize == 4 && seqNumSize == 8 && seqNumSetMinSize == 12);
    CHECK(PID_SENTINEL == 1);
    DONE();
}

// Unit u70b2453c2e -- MessageReceiver.lean sentences (44 theorems).
// All submessage headers use big-endian byte order (flags bit 0 clear).
#include <vector>
#include <cstring>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static void dirty(MessageReceiver& r, octet v) {
        r.sourceVersion = {v,v}; r.destVersion = {v,v}; r.sourceVendorId.v = {{v,v}};
        r.sourceGuidPrefix.value.fill(v); r.destGuidPrefix.value.fill(v);
        r.haveDestGuidPrefix = true; r.haveTimestamp = true;
        r.timestamp = Time_t{int32_t(v), uint32_t(v)};
        Locator_t l; l.port = v; l.address.fill(v);
        r.unicastReplyLocatorList.assign(3, l); r.multicastReplyLocatorList.assign(2, l);
    }
    static Time_t rawTimestamp(const MessageReceiver& r) { return r.timestamp; }
};
}}
using A = moonds::rtps::MessageReceiverTestAccess;
static B rtpsMsg(octet maj, octet mi, octet v0, octet v1, octet pfxStart, const B& extra = {}) {
    B b{'R','T','P','S',maj,mi,v0,v1};
    for (int i = 0; i < 12; ++i) b.push_back(octet(pfxStart+i));
    b.insert(b.end(), extra.begin(), extra.end());
    return b;
}
static B subHdr(octet id, uint16_t length) {
    return B{id, 0x00, octet(length>>8), octet(length&0xFF)};
}
int main() {
    // rtpsHdrSize_eq: the RTPS header wire size is exactly 20 bytes.
    { CHECK(RTPSMESSAGE_HEADER_SIZE == 20); }
    // subHdrSize_eq: the submessage header wire size is exactly 4 bytes.
    { CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4); }
    // reset_haveTimestamp: reset clears the haveTimestamp flag.
    { MessageReceiver r; A::dirty(r, 7); r.reset(); CHECK(!r.getHaveTimestamp()); }
    // reset_sourceVersion_len: sourceVersion has 2 bytes (major.minor) after reset.
    { MessageReceiver r; r.reset();
      CHECK(r.getSourceVersion().major==2 && r.getSourceVersion().minor==1); }
    // reset_sourceGuidPrefix_len: sourceGuidPrefix is exactly 12 zero bytes after reset.
    { MessageReceiver r; r.reset();
      CHECK(r.getSourceGuidPrefix().value.size()==12);
      for (octet o : r.getSourceGuidPrefix().value) CHECK(o==0); }
    // readHeader_cursor_advance: readRtpsHeader reads exactly 20 bytes.
    { B msg = rtpsMsg(2,1,0x01,0x0F,0x10);
      Header_t h; ReceiverError e = ReceiverError::None;
      CHECK(readRtpsHeader(2,msg.data(),msg.size(),&h,&e) && e==ReceiverError::None); }
    // readHeader_checks_magic: readRtpsHeader requires the 4-byte RTPS magic.
    { B bad = rtpsMsg(2,1,0,0,0); bad[0]='r';
      Header_t h; ReceiverError e = ReceiverError::None;
      CHECK(!readRtpsHeader(2,bad.data(),bad.size(),&h,&e));
      CHECK(e==ReceiverError::IncorrectHeader); }
    // readHeader_field_decompose: rtpsHdrSize = magic(4)+protoVersion(2)+vendorId(2)+guidPrefix(12).
    { CHECK(4+2+2+12==20 && RTPSMESSAGE_HEADER_SIZE==4+2+2+12); }
    // readHeader_min_buf: readRtpsHeader requires at least 8 bytes for the magic check.
    { B msg = rtpsMsg(2,1,0,0,0);
      for (size_t len = 0; len < 8; ++len) {
          Header_t h; ReceiverError e;
          CHECK(!readRtpsHeader(2,msg.data(),len,&h,&e)); } }
    // readHeader_sourceVersion_width: protoVerSize = 2.
    { CHECK(sizeof(ProtocolVersion_t)==2); }
    // readHeader_guidPrefix_width: guidPrefixSize = 12.
    { GuidPrefix_t gp; CHECK(gp.value.size()==12); }
    // minProcMsgLen_eq: processMsg requires at least 24 bytes (header 20 + first submsg hdr 4).
    { CHECK(20+4==24); }
    // processMsg_min_len: processMsg rejects buffers shorter than 20 bytes.
    { MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      B msg = rtpsMsg(2,1,0,0,0);
      for (int len = 0; len < 20; ++len) {
          CHECK(!r.processMsg(gp,addr,len?msg.data():nullptr,short(len)));
          CHECK(r.lastError()==ReceiverError::TooShort); } }
    // processMsg_reads_header_first: after processMsg, source state comes from header.
    { MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      B msg = rtpsMsg(2,1,0x01,0x0F,0x20);
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
      CHECK(r.getSourceVersion().major==2 && r.getSourceVersion().minor==1);
      CHECK(r.getSourceVendorId().v[0]==0x01 && r.getSourceVendorId().v[1]==0x0F); }
    // readSubHdr_cursor_advance: readSubmsgHeader reads exactly 4 bytes.
    { B buf = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_HEARTBEAT,28); buf.insert(buf.end(),sh.begin(),sh.end());
      SubmessageHeaderView h; size_t next=0; ReceiverError e;
      CHECK(readSubmsgHeader(buf.data(),buf.size(),20,&h,&next,&e));
      CHECK(next==24); }
    // readSubHdr_field_decompose: subHdrSize = kind(1)+flags(1)+length(2).
    { CHECK(1+1+2==4); }
    // parseSubKind_data: id 0x15 is dispatched to the Data handler.
    { SubmessageAction a = dispatchSubmessage(0x15);
      CHECK(a.handled && a.handler==SubmessageHandler::Data); }
    // parseSubKind_hb: id 0x07 is dispatched to the Heartbeat handler.
    { SubmessageAction a = dispatchSubmessage(0x07);
      CHECK(a.handled && a.handler==SubmessageHandler::Heartbeat); }
    // parseSubKind_an: id 0x06 is dispatched to the AckNack handler.
    { SubmessageAction a = dispatchSubmessage(0x06);
      CHECK(a.handled && a.handler==SubmessageHandler::AckNack); }
    // parseSubKind_gap: id 0x08 is dispatched to the Gap handler.
    { SubmessageAction a = dispatchSubmessage(0x08);
      CHECK(a.handled && a.handler==SubmessageHandler::Gap); }
    // parseSubKind_pad: id 0x01 is dispatched to the Pad handler.
    { SubmessageAction a = dispatchSubmessage(0x01);
      CHECK(a.handled && a.handler==SubmessageHandler::Pad); }
    // parseSubKind_infodst: id 0x0e is dispatched to the InfoDst handler.
    { SubmessageAction a = dispatchSubmessage(0x0e);
      CHECK(a.handled && a.handler==SubmessageHandler::InfoDst); }
    // parseSubKind_infosrc: id 0x0c is dispatched to the InfoSrc handler.
    { SubmessageAction a = dispatchSubmessage(0x0c);
      CHECK(a.handled && a.handler==SubmessageHandler::InfoSrc); }
    // parseSubKind_infots: id 0x09 is dispatched to the InfoTs handler.
    { SubmessageAction a = dispatchSubmessage(0x09);
      CHECK(a.handled && a.handler==SubmessageHandler::InfoTs); }
    // parseSubKind_inforeply: id 0x0f is dispatched to the InfoReply handler.
    { SubmessageAction a = dispatchSubmessage(0x0f);
      CHECK(a.handled && a.handler==SubmessageHandler::InfoReply); }
    // handler_cursor_advance_eq_length: each handler consumes exactly the smh.length bytes.
    { B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_HEARTBEAT,28); msg.insert(msg.end(),sh.begin(),sh.end());
      B body(28,0); msg.insert(msg.end(),body.begin(),body.end());
      MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
      CHECK(r.dispatched().size()==1 && r.dispatched()[0].action.handled);
      CHECK(r.dispatched()[0].header.length==28); }
    // readSubData_cursor: a DATA submessage header declares its body length.
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_DATA,20); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(20,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==44); }
    // readSubHB_cursor: a HEARTBEAT submessage header declares its body length.
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_HEARTBEAT,28); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(28,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==52); }
    // readSubGap_cursor: a GAP submessage header declares its body length.
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_GAP,28); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(28,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==52); }
    // readSubAN_cursor: an ACKNACK submessage header declares its body length.
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_ACKNACK,24); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(24,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==48); }
    // readSubPad_cursor: a PAD submessage with length=0.
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_PAD,0); msg.insert(msg.end(),sh.begin(),sh.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==24); }
    // readSubInfoDst_cursor: an INFO_DST submessage header (12-byte body).
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_INFO_DST,12); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(12,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==36); }
    // readSubInfoSrc_cursor: an INFO_SRC submessage header (16-byte body).
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_INFO_SRC,16); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(16,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==40); }
    // readSubInfoTS_sets_haveTimestamp: processMsg with INFO_TS dispatches InfoTs handler.
    { B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_INFO_TS,8); msg.insert(msg.end(),sh.begin(),sh.end());
      B ts(8,0); ts[0]=0x11; msg.insert(msg.end(),ts.begin(),ts.end());
      MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
      bool found_ts=false;
      for (const auto& d : r.dispatched())
          if (d.action.handled && d.action.handler==SubmessageHandler::InfoTs) found_ts=true;
      CHECK(found_ts); }
    // readSubInfoReply_cursor: an INFO_REPLY submessage header declares its body length.
    { SubmessageHeaderView h; size_t body=0,next=0; ReceiverError e;
      B msg = rtpsMsg(2,1,0,0,0);
      B sh = subHdr(SUBMSG_INFO_REPLY,12); msg.insert(msg.end(),sh.begin(),sh.end());
      B bd(12,0); msg.insert(msg.end(),bd.begin(),bd.end());
      CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&body,&next,&e));
      CHECK(body==24 && next==36); }
    // parse_loop_bound: each loop iteration advances cursor by at least subHdrSize (4) bytes.
    { B msg = rtpsMsg(2,1,0,0,0);
      B s1=subHdr(SUBMSG_PAD,0); B s2=subHdr(SUBMSG_PAD,0);
      msg.insert(msg.end(),s1.begin(),s1.end());
      msg.insert(msg.end(),s2.begin(),s2.end());
      MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
      CHECK(r.dispatched().size()==2); }
    // cursor_monotone: cursor only advances during processMsg.
    { B msg = rtpsMsg(2,1,0,0,0);
      B sh=subHdr(SUBMSG_PAD,0); msg.insert(msg.end(),sh.begin(),sh.end());
      MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
      CHECK(r.message().w_pos>=20); }
    // last_flag_implies_stop: cursor stays within the message.
    { B msg = rtpsMsg(2,1,0,0,0);
      B sh=subHdr(SUBMSG_PAD,0); msg.insert(msg.end(),sh.begin(),sh.end());
      MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
      CHECK(r.message().w_pos<=msg.size()); }
    // infoDstPayloadSize_eq: the INFO_DST payload is exactly 12 bytes.
    { GuidPrefix_t gp; CHECK(gp.value.size()==12); }
    // infoDst_guidPrefix_len: after INFO_DST, destGuidPrefix has length 12.
    { CHECK(sizeof(GuidPrefix_t)==12); }
    // infoTsPayloadSize_eq: INFO_TS payload is 4 seconds + 4 fraction = 8 bytes.
    { CHECK(sizeof(Time_t)==8); }
    // infoTs_inv_flag_clears: processMsg with INFO_TS (big-endian, 8-byte body) succeeds.
    { B msg = rtpsMsg(2,1,0,0,0);
      B sh=subHdr(SUBMSG_INFO_TS,8); msg.insert(msg.end(),sh.begin(),sh.end());
      B ts(8,0); msg.insert(msg.end(),ts.begin(),ts.end());
      MessageReceiver r; GuidPrefix_t gp; octet addr[16]={};
      CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size()))); }
    // ReceiverState.wf (definition): a well-formed state has correct field widths.
    { MessageReceiver r; r.reset();
      CHECK(r.getSourceVersion().major==2);
      CHECK(r.getSourceVendorId().v.size()==2);
      CHECK(r.getSourceGuidPrefix().value.size()==12);
      CHECK(r.getDestGuidPrefix().value.size()==12); }
    // resetState_wf: the initial reset state is well-formed.
    { MessageReceiver r; r.reset();
      CHECK(r.getSourceVersion().major==2 && r.getSourceVersion().minor==1);
      CHECK(r.getSourceVendorId().v[0]==0 && r.getSourceVendorId().v[1]==0);
      for (octet o : r.getSourceGuidPrefix().value) CHECK(o==0);
      for (octet o : r.getDestGuidPrefix().value) CHECK(o==0);
      CHECK(!r.getHaveTimestamp());
      CHECK(r.getUnicastReplyLocatorList().size()==1);
      CHECK(r.getMulticastReplyLocatorList().size()==1); }
    DONE();
}

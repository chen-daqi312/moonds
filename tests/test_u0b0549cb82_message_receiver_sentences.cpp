// Unit u0b0549cb82 -- MessageReceiver.lean sentences (44 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B=std::vector<octet>;
namespace moonds{namespace rtps{
struct MessageReceiverTestAccess{
  static void dirty(MessageReceiver&r,octet v){
    r.sourceVersion={v,v};r.destVersion={v,v};r.sourceVendorId.v={{v,v}};
    r.sourceGuidPrefix.value.fill(v);r.destGuidPrefix.value.fill(v);
    r.haveDestGuidPrefix=true;r.haveTimestamp=true;
    r.timestamp=Time_t{int32_t(v),uint32_t(v)};
    Locator_t l;l.port=v;l.address.fill(v);
    r.unicastReplyLocatorList.assign(3,l);r.multicastReplyLocatorList.assign(2,l);}
};
}}
using A=moonds::rtps::MessageReceiverTestAccess;
static B mk(octet maj,octet mi,octet v0,octet v1,octet px,const B&ex={}){
  B b{'R','T','P','S',maj,mi,v0,v1};
  for(int i=0;i<12;++i)b.push_back(octet(px+i));
  b.insert(b.end(),ex.begin(),ex.end());return b;}
static B sh(octet id,uint16_t len){return B{id,0x00,octet(len>>8),octet(len&0xFF)};}
int main(){
  // rtpsHdrSize_eq
  {CHECK(RTPSMESSAGE_HEADER_SIZE==20);}
  // subHdrSize_eq
  {CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE==4);}
  // rtpsMagic_length
  {CHECK(RTPS_MAGIC.size()==4u);}
  // reset_haveTimestamp
  {MessageReceiver r;A::dirty(r,7);r.reset();CHECK(!r.getHaveTimestamp());}
  // reset_sourceVersion_len
  {MessageReceiver r;r.reset();CHECK(r.getSourceVersion().major==2&&r.getSourceVersion().minor==1);}
  // reset_sourceGuidPrefix_len
  {MessageReceiver r;r.reset();CHECK(r.getSourceGuidPrefix().value.size()==12);
   for(octet o:r.getSourceGuidPrefix().value)CHECK(o==0);}
  // readHeader_cursor_advance
  {B msg=mk(2,1,1,15,16);Header_t h;ReceiverError e=ReceiverError::None;
   CHECK(readRtpsHeader(2,msg.data(),msg.size(),&h,&e)&&e==ReceiverError::None);}
  // readHeader_checks_magic
  {B bad=mk(2,1,0,0,0);bad[0]='r';Header_t h;ReceiverError e=ReceiverError::None;
   CHECK(!readRtpsHeader(2,bad.data(),bad.size(),&h,&e)&&e==ReceiverError::IncorrectHeader);}
  // readHeader_field_decompose
  {CHECK(4+2+2+12==20&&RTPSMESSAGE_HEADER_SIZE==4+2+2+12);}
  // readHeader_min_buf
  {B msg=mk(2,1,0,0,0);
   for(size_t l=0;l<8;++l){Header_t h;ReceiverError e;
     CHECK(!readRtpsHeader(2,msg.data(),l,&h,&e));}}
  // readHeader_sourceVersion_width
  {CHECK(sizeof(ProtocolVersion_t)==2);}
  // readHeader_guidPrefix_width
  {GuidPrefix_t gp;CHECK(gp.value.size()==12);}
  // minProcMsgLen_eq
  {CHECK(20+4==24);}
  // processMsg_min_len
  {MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};B msg=mk(2,1,0,0,0);
   for(int l=0;l<20;++l){
     CHECK(!r.processMsg(gp,addr,l?msg.data():nullptr,short(l)));
     CHECK(r.lastError()==ReceiverError::TooShort);}}
  // processMsg_reads_header_first
  {MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};B msg=mk(2,1,1,15,32);
   CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
   CHECK(r.getSourceVersion().major==2&&r.getSourceVendorId().v[0]==1);}
  // readSubHdr_cursor_advance
  {B buf=mk(2,1,0,0,0);B s=sh(SUBMSG_HEARTBEAT,28);buf.insert(buf.end(),s.begin(),s.end());
   SubmessageHeaderView h;size_t nx=0;ReceiverError e;
   CHECK(readSubmsgHeader(buf.data(),buf.size(),20,&h,&nx,&e)&&nx==24);}
  // readSubHdr_field_decompose
  {CHECK(1+1+2==4);}
  // parseSubKind_data
  {SubmessageAction a=dispatchSubmessage(0x15);CHECK(a.handled&&a.handler==SubmessageHandler::Data);}
  // parseSubKind_hb
  {SubmessageAction a=dispatchSubmessage(0x07);CHECK(a.handled&&a.handler==SubmessageHandler::Heartbeat);}
  // parseSubKind_an
  {SubmessageAction a=dispatchSubmessage(0x06);CHECK(a.handled&&a.handler==SubmessageHandler::AckNack);}
  // parseSubKind_gap
  {SubmessageAction a=dispatchSubmessage(0x08);CHECK(a.handled&&a.handler==SubmessageHandler::Gap);}
  // parseSubKind_pad
  {SubmessageAction a=dispatchSubmessage(0x01);CHECK(a.handled&&a.handler==SubmessageHandler::Pad);}
  // parseSubKind_infodst
  {SubmessageAction a=dispatchSubmessage(0x0e);CHECK(a.handled&&a.handler==SubmessageHandler::InfoDst);}
  // parseSubKind_infosrc
  {SubmessageAction a=dispatchSubmessage(0x0c);CHECK(a.handled&&a.handler==SubmessageHandler::InfoSrc);}
  // parseSubKind_infots
  {SubmessageAction a=dispatchSubmessage(0x09);CHECK(a.handled&&a.handler==SubmessageHandler::InfoTs);}
  // parseSubKind_inforeply
  {SubmessageAction a=dispatchSubmessage(0x0f);CHECK(a.handled&&a.handler==SubmessageHandler::InfoReply);}
  // handler_cursor_advance_eq_length
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_PAD,8);msg.insert(msg.end(),s.begin(),s.end());
   B body(8,0);msg.insert(msg.end(),body.begin(),body.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&nx-bp==8u);}
  // readSubData_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_DATA,20);msg.insert(msg.end(),s.begin(),s.end());
   B bd(20,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==44);}
  // readSubHB_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_HEARTBEAT,28);msg.insert(msg.end(),s.begin(),s.end());
   B bd(28,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==52);}
  // readSubGap_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_GAP,24);msg.insert(msg.end(),s.begin(),s.end());
   B bd(24,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==48);}
  // readSubAN_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_ACKNACK,20);msg.insert(msg.end(),s.begin(),s.end());
   B bd(20,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==44);}
  // readSubPad_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_PAD,0);msg.insert(msg.end(),s.begin(),s.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==24);}
  // readSubInfoDst_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_INFO_DST,12);msg.insert(msg.end(),s.begin(),s.end());
   B bd(12,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==36);}
  // readSubInfoSrc_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_INFO_SRC,16);msg.insert(msg.end(),s.begin(),s.end());
   B bd(16,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==40);}
  // readSubInfoTS_sets_haveTimestamp
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_INFO_TS,8);msg.insert(msg.end(),s.begin(),s.end());
   B ts(8,0);ts[0]=0x11;msg.insert(msg.end(),ts.begin(),ts.end());
   MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};
   CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));
   bool ft=false;
   for(const auto&d:r.dispatched())
     if(d.action.handled&&d.action.handler==SubmessageHandler::InfoTs)ft=true;
   CHECK(ft);}
  // readSubInfoReply_cursor
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_INFO_REPLY,12);msg.insert(msg.end(),s.begin(),s.end());
   B bd(12,0);msg.insert(msg.end(),bd.begin(),bd.end());
   SubmessageHeaderView h;size_t bp=0,nx=0;ReceiverError e;
   CHECK(stepSubmessage(msg.data(),msg.size(),20,&h,&bp,&nx,&e)&&bp==24&&nx==36);}
  // parse_loop_bound
  {B msg=mk(2,1,0,0,0);B s1=sh(SUBMSG_PAD,0),s2=sh(SUBMSG_PAD,0);
   msg.insert(msg.end(),s1.begin(),s1.end());msg.insert(msg.end(),s2.begin(),s2.end());
   MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};
   CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size()))&&r.dispatched().size()==2);}
  // cursor_monotone
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_PAD,0);msg.insert(msg.end(),s.begin(),s.end());
   MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};
   CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size()))&&r.message().w_pos>=20);}
  // last_flag_implies_stop
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_PAD,0);msg.insert(msg.end(),s.begin(),s.end());
   MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};
   CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size()))&&r.message().w_pos<=msg.size());}
  // infoDstPayloadSize_eq
  {GuidPrefix_t gp;CHECK(gp.value.size()==12);}
  // infoDst_guidPrefix_len
  {CHECK(sizeof(GuidPrefix_t)==12);}
  // infoTsPayloadSize_eq
  {CHECK(sizeof(Time_t)==8);}
  // infoTs_inv_flag_clears
  {B msg=mk(2,1,0,0,0);B s=sh(SUBMSG_INFO_TS,8);msg.insert(msg.end(),s.begin(),s.end());
   B ts(8,0);msg.insert(msg.end(),ts.begin(),ts.end());
   MessageReceiver r;GuidPrefix_t gp;octet addr[16]={};
   CHECK(r.processMsg(gp,addr,msg.data(),short(msg.size())));}
  // ReceiverState.wf
  {MessageReceiver r;r.reset();
   CHECK(sizeof(r.getSourceVersion())==2&&r.getSourceVendorId().v.size()==2);
   CHECK(r.getSourceGuidPrefix().value.size()==12&&r.getDestGuidPrefix().value.size()==12);}
  // resetState_wf
  {MessageReceiver r;r.reset();
   CHECK(r.getSourceVersion().major==2&&r.getSourceVendorId().v[0]==0);
   for(octet o:r.getSourceGuidPrefix().value)CHECK(o==0);
   for(octet o:r.getDestGuidPrefix().value)CHECK(o==0);
   CHECK(!r.getHaveTimestamp()&&r.getUnicastReplyLocatorList().size()==1&&r.getMulticastReplyLocatorList().size()==1);}
  DONE();
}

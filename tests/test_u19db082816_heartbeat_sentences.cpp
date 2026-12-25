// Unit u19db082816 — HeartbeatSubmessage.lean (21 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static B be32v(uint32_t v){return B{octet(v>>24),octet(v>>16),octet(v>>8),octet(v)};}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static B encSNv(const SequenceNumber_t& s){return cat(be32v(uint32_t(s.high)),be32v(s.low));}
static SubmsgHeartbeat_t hb(bool E,bool F,bool L){
    SubmsgHeartbeat_t h; h.endiannessFlag=E; h.finalFlag=F; h.livelinessFlag=L;
    h.readerId=EntityId_t(0xC1,0xC2,0xC3,0xC4); h.writerId=EntityId_t(0xD1,0xD2,0xD3,0xD4);
    h.firstSN.high=0; h.firstSN.low=7u; h.lastSN.high=2; h.lastSN.low=0xBEEF0000u;
    h.count=0x12345678; return h;}
static B body(const SubmsgHeartbeat_t& h){
    B b(h.readerId.value.begin(),h.readerId.value.end());
    b=cat(b,B(h.writerId.value.begin(),h.writerId.value.end()));
    return cat(cat(cat(b,encSNv(h.firstSN)),encSNv(h.lastSN)),be32v(uint32_t(h.count)));}
static B submsg(SubmsgHeartbeat_t h,uint32_t cap=RTPSMESSAGE_MAX_SIZE){
    CDRMessage_t m; C::initCDRMsg(&m,cap); C::createSubmessageHeartbeat(&m,&h);
    return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static const B kBody={
    0xC1,0xC2,0xC3,0xC4,0xD1,0xD2,0xD3,0xD4,
    0,0,0,0,0,0,0,7, 0,0,0,2,0xBE,0xEF,0,0,
    0x12,0x34,0x56,0x78};
int main(){
    // body_length: body is always 28 octets.
    for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1; CHECK(submsg(hb(E,F,L)).size()-4==28);}
    // body_ids_first: first 8 bytes of body are readerId++writerId.
    {B s=submsg(hb(false,false,false));
     CHECK((B(s.begin()+4,s.begin()+8)==B{0xC1,0xC2,0xC3,0xC4}));
     CHECK((B(s.begin()+8,s.begin()+12)==B{0xD1,0xD2,0xD3,0xD4}));}
    // body_after_ids: after the two ids come firstSN, lastSN and count.
    {SubmsgHeartbeat_t h=hb(false,false,false); B s=submsg(h);
     CHECK(B(s.begin()+4,s.end())==kBody);
     CHECK(B(s.begin()+12,s.end())==cat(cat(encSNv(h.firstSN),encSNv(h.lastSN)),be32v(uint32_t(h.count))));}
    // body_endian_free: body bytes independent of endiannessFlag.
    for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1;
      CHECK(B(submsg(hb(E,F,L)).begin()+4,submsg(hb(E,F,L)).end())==kBody);}
    // flags_value: flagsEFL(E,F,L)=(E?1:0)+(F?2:0)+(L?4:0).
    for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1; CHECK(submsg(hb(E,F,L))[1]==octet(b));}
    // flags_bit0: bit 0 set iff endiannessFlag.
    for (int e=0;e<2;++e) CHECK(((submsg(hb(e,false,false))[1]&1)==1)==(e==1));
    // flags_bit1: bit 1 set iff finalFlag.
    for (int f=0;f<2;++f) CHECK((((submsg(hb(false,f,false))[1]>>1)&1)==1)==(f==1));
    // flags_bit2: bit 2 set iff livelinessFlag.
    for (int l=0;l<2;++l) CHECK((((submsg(hb(false,false,l))[1]>>2)&1)==1)==(l==1));
    // flags_lt_8: flags octet always < 8.
    for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1; CHECK(submsg(hb(E,F,L))[1]<8);}
    // flags_ignore_prior: prior flags reset before loop.
    {SubmsgHeartbeat_t h=hb(false,false,false); for (bool& f:h.SubmessageHeader.flags) f=true;
     CHECK(submsg(h)[1]==0);}
    // flags_loop_idempotent: 8 passes equal 1 pass.
    for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1;
      SubmsgHeartbeat_t one=hb(E,F,L),eight=hb(E,F,L); Endianness_t e1=BIGEND,e8=BIGEND;
      C::heartbeatFlagStep(&one,&e1); for (int k=0;k<8;++k) C::heartbeatFlagStep(&eight,&e8);
      CHECK(one.SubmessageHeader.flagsOctet()==eight.SubmessageHeader.flagsOctet()&&e1==e8);}
    // declared_endian: E=true->BIGEND; E=false->LITTLEEND.
    for (int e=0;e<2;++e){SubmsgHeartbeat_t h=hb(e,false,false); Endianness_t d=LITTLEEND;
      C::heartbeatFlagStep(&h,&d); CHECK(d==(e?BIGEND:LITTLEEND));}
    // bit0_declares_big: bit 0 set comes with BIGEND.
    for (int f=0;f<2;++f) for (int l=0;l<2;++l){SubmsgHeartbeat_t h=hb(true,f,l); Endianness_t e=LITTLEEND;
      C::heartbeatFlagStep(&h,&e); CHECK((h.SubmessageHeader.flagsOctet()&1)==1&&e==BIGEND);}
    // subHeader_id: caller-supplied submessageId emitted unchanged.
    {SubmsgHeartbeat_t h=hb(false,false,false); h.SubmessageHeader.submessageId=0x99;
     CHECK(submsg(h)[0]==0x99); CHECK(submsg(hb(true,false,false))[0]==SUBMSG_HEARTBEAT);}
    // subHeader_length_field: bytes 2-3 encode constant body length 28.
    {B s=submsg(hb(true,true,true)); CHECK(s[2]==0&&s[3]==28);}
    // subHeader_length: submessage header is 4 octets.
    {CHECK(submsg(hb(false,true,true)).size()==4+28);}
    // createSubmessageRef_truncated: 4-octet buffer -> header only.
    for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1;
      CHECK((submsg(hb(E,F,L),RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)==B{SUBMSG_HEARTBEAT,octet(b),0,28}));}
    // createMessageRef_header_only: 20-octet buffer -> RTPS header only.
    {GuidPrefix_t gr; for (int i=0;i<12;++i) gr.value[i]=octet(0xC0+i);
     CDRMessage_t m; C::initCDRMsg(&m,RTPSMESSAGE_HEADER_SIZE);
     SubmsgHeartbeat_t h=hb(true,false,false); C::createMessageHeartbeat(&m,gr,&h);
     B s(m.buffer.begin(),m.buffer.begin()+m.w_pos); CHECK(s.size()==20);
     CHECK((B(s.begin(),s.begin()+4)==B{'R','T','P','S'}));
     CHECK((B(s.begin()+8,s.end())==B(gr.value.begin(),gr.value.end())));}
    // createSubmessage_full: cap>=32 -> subHeader++body.
    {SubmsgHeartbeat_t h=hb(true,true,false);
     B sf=submsg(h,32); B ss=submsg(h,31);
     CHECK(sf==cat(B{SUBMSG_HEARTBEAT,3,0,28},body(h))); CHECK(ss.size()==4);}
    // createMessage_full: cap>=52 -> RTPS header++subHeader++body.
    {GuidPrefix_t gr; for (int i=0;i<12;++i) gr.value[i]=octet(0xC0+i);
     const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gr.value.begin(),gr.value.end()));
     SubmsgHeartbeat_t h=hb(false,true,true);
     CDRMessage_t m; C::initCDRMsg(&m,52); C::createMessageHeartbeat(&m,gr,&h);
     B s(m.buffer.begin(),m.buffer.begin()+m.w_pos);
     CHECK(s==cat(cat(rtps,B{SUBMSG_HEARTBEAT,6,0,28}),body(h)));
     CDRMessage_t m2; C::initCDRMsg(&m2,51); C::createMessageHeartbeat(&m2,gr,&h);
     CHECK(m2.w_pos==20);}
    // createMessage_length: full Heartbeat message is exactly 52 octets.
    {GuidPrefix_t gr; for (int b=0;b<8;++b){bool E=b&1,F=(b>>1)&1,L=(b>>2)&1;
      CDRMessage_t m; C::initCDRMsg(&m,52); SubmsgHeartbeat_t h=hb(E,F,L);
      C::createMessageHeartbeat(&m,gr,&h); CHECK(m.w_pos==52);}
     for (uint32_t cap:{52u,64u,uint32_t(RTPSMESSAGE_MAX_SIZE)}){
       CDRMessage_t m; C::initCDRMsg(&m,cap); SubmsgHeartbeat_t h=hb(true,true,true);
       C::createMessageHeartbeat(&m,gr,&h); CHECK(m.w_pos==52);}}
    DONE();}

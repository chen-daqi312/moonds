// Unit u19db082816 — AckNackSubmessage.lean (20 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static B be32v(uint32_t v){return B{octet(v>>24),octet(v>>16),octet(v>>8),octet(v)};}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static B encSNv(const SequenceNumber_t& s){return cat(be32v(uint32_t(s.high)),be32v(s.low));}
static SubmsgAcknack_t an(bool E,bool F,uint32_t words){
    SubmsgAcknack_t a; a.endiannessFlag=E; a.finalFlag=F;
    a.readerId=EntityId_t(0xAA,0xBB,0xCC,0x07); a.writerId=EntityId_t(0xDD,0xEE,0xFF,0x02);
    a.readerSNState.base.high=2; a.readerSNState.base.low=0x11223344u;
    a.readerSNState.numBits=32*words;
    for (uint32_t i=0;i<words;++i) a.readerSNState.bitmap.push_back(0xF0F00000u+i);
    a.count=0x0102; return a;}
static B tail(const SubmsgAcknack_t& a){B t=be32v(a.readerSNState.numBits);
    for (uint32_t w:a.readerSNState.bitmap) t=cat(t,be32v(w)); return t;}
static B body(const SubmsgAcknack_t& a){
    B b(a.readerId.value.begin(),a.readerId.value.end());
    b=cat(b,B(a.writerId.value.begin(),a.writerId.value.end()));
    b=cat(b,encSNv(a.readerSNState.base)); b=cat(b,tail(a)); return cat(b,be32v(uint32_t(a.count)));}
static B submsg(SubmsgAcknack_t a,uint32_t cap=RTPSMESSAGE_MAX_SIZE){
    CDRMessage_t m; C::initCDRMsg(&m,cap); C::createSubmessageAcknack(&m,&a);
    return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
int main(){
    // body_length: body is 20+tail octets.
    for (uint32_t w=0;w<4;++w){SubmsgAcknack_t a=an(true,false,w); CHECK(submsg(a).size()-4==20+tail(a).size());}
    // body_ids_first: first 8 bytes of body are readerId++writerId.
    {B s=submsg(an(false,false,0));
     CHECK((B(s.begin()+4,s.begin()+8)==B{0xAA,0xBB,0xCC,0x07}));
     CHECK((B(s.begin()+8,s.begin()+12)==B{0xDD,0xEE,0xFF,0x02}));}
    // body_count_last: last 4 bytes of body are count big-endian.
    {SubmsgAcknack_t a=an(false,false,0); a.count=0x01020304;
     B s=submsg(a); CHECK((B(s.end()-4,s.end())==B{1,2,3,4}));}
    // body_endian_free: body bytes independent of endiannessFlag.
    for (uint32_t w=0;w<2;++w){B b1=submsg(an(true,false,w)),b0=submsg(an(false,false,w));
      CHECK(B(b1.begin()+4,b1.end())==B(b0.begin()+4,b0.end()));}
    // flags_value: flagsEF(E,F)=(E?1:0)+(F?2:0).
    for (int i=0;i<4;++i){bool E=i&1,F=(i>>1)&1; CHECK(submsg(an(E,F,0))[1]==octet(i));}
    // flags_bit0: bit 0 set iff endiannessFlag.
    for (int e=0;e<2;++e) CHECK(((submsg(an(e,false,0))[1]&1)==1)==(e==1));
    // flags_bit1: bit 1 set iff finalFlag.
    for (int f=0;f<2;++f) CHECK((((submsg(an(false,f,0))[1]>>1)&1)==1)==(f==1));
    // flags_lt_4: flags octet always < 4.
    for (int i=0;i<4;++i) CHECK(submsg(an(i&1,(i>>1)&1,0))[1]<4);
    // flags_ignore_prior: prior flags reset before loop.
    {SubmsgAcknack_t a=an(true,false,0); for (bool& f:a.SubmessageHeader.flags) f=true; CHECK(submsg(a)[1]==1);}
    // flags_loop_idempotent: 8 passes equal 1 pass.
    for (int i=0;i<4;++i){bool E=i&1,F=(i>>1)&1;
      SubmsgAcknack_t one=an(E,F,0),eight=an(E,F,0); Endianness_t e1=BIGEND,e8=BIGEND;
      C::acknackFlagStep(&one,&e1); for (int k=0;k<8;++k) C::acknackFlagStep(&eight,&e8);
      CHECK(one.SubmessageHeader.flagsOctet()==eight.SubmessageHeader.flagsOctet()&&e1==e8);}
    // declared_endian: E=true->BIGEND; E=false->LITTLEEND.
    for (int e=0;e<2;++e){SubmsgAcknack_t a=an(e,false,0); Endianness_t d=LITTLEEND;
      C::acknackFlagStep(&a,&d); CHECK(d==(e?BIGEND:LITTLEEND));}
    // bit0_declares_big: bit 0 set comes with BIGEND.
    for (int f=0;f<2;++f){SubmsgAcknack_t a=an(true,f,0); Endianness_t e=LITTLEEND;
      C::acknackFlagStep(&a,&e); CHECK((a.SubmessageHeader.flagsOctet()&1)==1&&e==BIGEND);}
    // subHeader_id: caller-supplied submessageId emitted unchanged.
    {SubmsgAcknack_t a=an(false,false,0); a.SubmessageHeader.submessageId=0x77;
     CHECK(submsg(a)[0]==0x77); CHECK(submsg(an(true,false,0))[0]==SUBMSG_ACKNACK);}
    // subHeader_length_field: bytes 2-3 encode body length big-endian.
    {SubmsgAcknack_t a=an(true,true,2); B s=submsg(a); size_t n=body(a).size();
     CHECK(s[2]==octet(n/256%256)&&s[3]==octet(n%256));}
    // subHeader_length: submessage header is 4 octets.
    {SubmsgAcknack_t a=an(false,false,1); CHECK(submsg(a).size()==4+body(a).size());}
    // createSubmessageRef_truncated: 4-octet buffer -> header only.
    for (uint32_t w=0;w<3;++w){SubmsgAcknack_t a=an(true,true,w); size_t n=body(a).size();
      B s=submsg(a,RTPSMESSAGE_SUBMESSAGEHEADER_SIZE); CHECK(s.size()==4&&s[0]==SUBMSG_ACKNACK);
      CHECK(s[2]==octet(n/256%256)&&s[3]==octet(n%256));}
    // createMessageRef_header_only: 20-octet buffer -> RTPS header only.
    {GuidPrefix_t gp; for (int i=0;i<12;++i) gp.value[i]=octet(0xA0+i);
     CDRMessage_t m; C::initCDRMsg(&m,RTPSMESSAGE_HEADER_SIZE);
     SubmsgAcknack_t a=an(true,false,1); C::createMessageAcknack(&m,gp,&a);
     B s(m.buffer.begin(),m.buffer.begin()+m.w_pos); CHECK(s.size()==20);
     CHECK((B(s.begin(),s.begin()+4)==B{'R','T','P','S'}));
     CHECK((B(s.begin()+8,s.end())==B(gp.value.begin(),gp.value.end())));}
    // createSubmessage_full: cap>=4+body -> subHeader++body.
    {SubmsgAcknack_t a=an(true,false,1); size_t n=body(a).size();
     B sf=submsg(a,uint32_t(4+n)); B ss=submsg(a,uint32_t(3+n));
     CHECK(sf==cat(B{SUBMSG_ACKNACK,1,octet(n/256),octet(n%256)},body(a))); CHECK(ss.size()==4);}
    // createMessage_full: cap>=24+body -> RTPS header++subHeader++body.
    {GuidPrefix_t gp; for (int i=0;i<12;++i) gp.value[i]=octet(0xA0+i);
     const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gp.value.begin(),gp.value.end()));
     SubmsgAcknack_t a=an(true,true,2); size_t n=body(a).size();
     CDRMessage_t m; C::initCDRMsg(&m,uint32_t(24+n)); C::createMessageAcknack(&m,gp,&a);
     B s(m.buffer.begin(),m.buffer.begin()+m.w_pos);
     CHECK(s==cat(cat(rtps,B{SUBMSG_ACKNACK,3,octet(n/256),octet(n%256)}),body(a)));
     CDRMessage_t m2; C::initCDRMsg(&m2,uint32_t(23+n)); C::createMessageAcknack(&m2,gp,&a);
     CHECK(m2.w_pos==20);}
    // createMessage_length: full AckNack message is 44+tail octets.
    {GuidPrefix_t gp; for (uint32_t w=0;w<4;++w){SubmsgAcknack_t a=an(false,true,w);
      CDRMessage_t m; C::initCDRMsg(&m,RTPSMESSAGE_MAX_SIZE); C::createMessageAcknack(&m,gp,&a);
      CHECK(m.w_pos==44+tail(a).size());}}
    DONE();}

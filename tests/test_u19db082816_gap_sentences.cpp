// Unit u19db082816 — GapSubmessage.lean (19 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static B be32v(uint32_t v){return B{octet(v>>24),octet(v>>16),octet(v>>8),octet(v)};}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static B encSNv(const SequenceNumber_t& s){return cat(be32v(uint32_t(s.high)),be32v(s.low));}
static SubmsgGap_t gp(bool E,uint32_t words){
    SubmsgGap_t g; g.endiannessFlag=E;
    g.readerId=EntityId_t(0x01,0x03,0x05,0x04); g.writerId=EntityId_t(0x07,0x09,0x0B,0x03);
    g.gapStart.high=0; g.gapStart.low=0xDEADBEEFu;
    g.gapList.base.high=1; g.gapList.base.low=0x0F0E0D0Cu;
    g.gapList.numBits=32*words;
    for (uint32_t i=0;i<words;++i) g.gapList.bitmap.push_back(0xABCD0000u+i); return g;}
static B tail(const SubmsgGap_t& g){B t=be32v(g.gapList.numBits);
    for (uint32_t w:g.gapList.bitmap) t=cat(t,be32v(w)); return t;}
static B encSNSetv(const SubmsgGap_t& g){return cat(encSNv(g.gapList.base),tail(g));}
static B body(const SubmsgGap_t& g){
    B b(g.readerId.value.begin(),g.readerId.value.end());
    b=cat(b,B(g.writerId.value.begin(),g.writerId.value.end()));
    b=cat(b,encSNv(g.gapStart)); return cat(b,encSNSetv(g));}
static B submsg(SubmsgGap_t g,uint32_t cap=RTPSMESSAGE_MAX_SIZE){
    CDRMessage_t m; C::initCDRMsg(&m,cap); C::createSubmessageGap(&m,&g);
    return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
int main(){
    // body_length: body is 24+tail octets.
    for (uint32_t w=0;w<4;++w){SubmsgGap_t g=gp(true,w); CHECK(submsg(g).size()-4==24+tail(g).size());}
    // body_ids_first: first 8 bytes of body are readerId++writerId.
    {B s=submsg(gp(false,0));
     CHECK((B(s.begin()+4,s.begin()+8)==B{0x01,0x03,0x05,0x04}));
     CHECK((B(s.begin()+8,s.begin()+12)==B{0x07,0x09,0x0B,0x03}));}
    // body_after_ids: after the two ids come gapStart then gapList.
    {SubmsgGap_t g=gp(false,1); g.gapStart.high=0; g.gapStart.low=0x01020304u;
     B s=submsg(g);
     CHECK(s[4+8]==0&&s[4+9]==0&&s[4+10]==0&&s[4+11]==0);
     CHECK(s[4+12]==0x01&&s[4+13]==0x02&&s[4+14]==0x03&&s[4+15]==0x04);
     CHECK(B(s.begin()+4,s.end())==body(g));}
    // body_endian_free: body bytes independent of endiannessFlag.
    for (uint32_t w=0;w<2;++w){B b1=submsg(gp(true,w)),b0=submsg(gp(false,w));
      CHECK(B(b1.begin()+4,b1.end())==B(b0.begin()+4,b0.end()));}
    // flags_value: flagsE(E)=(E?1:0).
    for (int e=0;e<2;++e) CHECK(submsg(gp(e,0))[1]==octet(e));
    // flags_bit0: bit 0 set iff endiannessFlag.
    for (int e=0;e<2;++e) CHECK(((submsg(gp(e,0))[1]&1)==1)==(e==1));
    // flags_lt_2: flags octet always < 2.
    for (int e=0;e<2;++e) CHECK(submsg(gp(e,0))[1]<2);
    // flags_ignore_prior: prior flags reset before loop.
    {SubmsgGap_t g=gp(false,0); for (bool& f:g.SubmessageHeader.flags) f=true; CHECK(submsg(g)[1]==0);}
    // flags_loop_idempotent: 8 passes equal 1 pass.
    for (int e=0;e<2;++e){SubmsgGap_t one=gp(e,0),eight=gp(e,0); Endianness_t e1=BIGEND,e8=BIGEND;
      C::gapFlagStep(&one,&e1); for (int k=0;k<8;++k) C::gapFlagStep(&eight,&e8);
      CHECK(one.SubmessageHeader.flagsOctet()==eight.SubmessageHeader.flagsOctet()&&e1==e8);}
    // declared_endian: E=true->BIGEND; E=false->LITTLEEND.
    for (int e=0;e<2;++e){SubmsgGap_t g=gp(e,0); Endianness_t d=LITTLEEND;
      C::gapFlagStep(&g,&d); CHECK(d==(e?BIGEND:LITTLEEND));}
    // bit0_declares_big: bit 0 set comes with BIGEND.
    {SubmsgGap_t g=gp(true,0); Endianness_t e=LITTLEEND; C::gapFlagStep(&g,&e);
     CHECK(g.SubmessageHeader.flagsOctet()==1&&e==BIGEND);}
    // subHeader_id: caller-supplied submessageId emitted unchanged.
    {SubmsgGap_t g=gp(false,0); g.SubmessageHeader.submessageId=0x88;
     CHECK(submsg(g)[0]==0x88); CHECK(submsg(gp(true,0))[0]==SUBMSG_GAP);}
    // subHeader_length_field: bytes 2-3 encode body length big-endian.
    {SubmsgGap_t g=gp(true,3); B s=submsg(g); size_t n=body(g).size();
     CHECK(s[2]==octet(n/256%256)&&s[3]==octet(n%256));}
    // subHeader_length: submessage header is 4 octets.
    {SubmsgGap_t g=gp(false,1); CHECK(submsg(g).size()==4+body(g).size());}
    // createSubmessageRef_truncated: 4-octet buffer -> header only.
    for (uint32_t w=0;w<3;++w){SubmsgGap_t g=gp(true,w); size_t n=body(g).size();
      B s=submsg(g,RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
      CHECK(s.size()==4&&s[0]==SUBMSG_GAP&&s[2]==octet(n/256%256)&&s[3]==octet(n%256));}
    // createMessageRef_header_only: 20-octet buffer -> RTPS header only.
    {GuidPrefix_t gr; for (int i=0;i<12;++i) gr.value[i]=octet(0xB0+i);
     CDRMessage_t m; C::initCDRMsg(&m,RTPSMESSAGE_HEADER_SIZE);
     SubmsgGap_t g=gp(true,1); C::createMessageGap(&m,gr,&g);
     B s(m.buffer.begin(),m.buffer.begin()+m.w_pos); CHECK(s.size()==20);
     CHECK((B(s.begin(),s.begin()+4)==B{'R','T','P','S'}));
     CHECK((B(s.begin()+8,s.end())==B(gr.value.begin(),gr.value.end())));}
    // createSubmessage_full: cap>=4+body -> subHeader++body.
    {SubmsgGap_t g=gp(false,1); size_t n=body(g).size();
     B sf=submsg(g,uint32_t(4+n)); B ss=submsg(g,uint32_t(3+n));
     CHECK(sf==cat(B{SUBMSG_GAP,0,octet(n/256),octet(n%256)},body(g))); CHECK(ss.size()==4);}
    // createMessage_full: cap>=24+body -> RTPS header++subHeader++body.
    {GuidPrefix_t gr; for (int i=0;i<12;++i) gr.value[i]=octet(0xB0+i);
     const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gr.value.begin(),gr.value.end()));
     SubmsgGap_t g=gp(true,2); size_t n=body(g).size();
     CDRMessage_t m; C::initCDRMsg(&m,uint32_t(24+n)); C::createMessageGap(&m,gr,&g);
     B s(m.buffer.begin(),m.buffer.begin()+m.w_pos);
     CHECK(s==cat(cat(rtps,B{SUBMSG_GAP,1,octet(n/256),octet(n%256)}),body(g)));
     CDRMessage_t m2; C::initCDRMsg(&m2,uint32_t(23+n)); C::createMessageGap(&m2,gr,&g);
     CHECK(m2.w_pos==20);}
    // createMessage_length: full Gap message is 48+tail octets.
    {GuidPrefix_t gr; for (uint32_t w=0;w<4;++w){SubmsgGap_t g=gp(false,w);
      CDRMessage_t m; C::initCDRMsg(&m,RTPSMESSAGE_MAX_SIZE); C::createMessageGap(&m,gr,&g);
      CHECK(m.w_pos==48+tail(g).size());}}
    DONE();}

// Unit u2af07f54c6 — GapSubmessage.lean (19 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator; using B=std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static B be32(uint32_t v){return B{octet(v>>24),octet(v>>16),octet(v>>8),octet(v)};}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static B encSN(const SequenceNumber_t& s){return cat(be32(uint32_t(s.high)),be32(s.low));}
static SubmsgGap_t sample(bool E,size_t w){SubmsgGap_t g;g.endiannessFlag=E;g.readerId=EntityId_t(1,2,3,7);g.writerId=EntityId_t(4,5,6,2);g.gapStart.high=0;g.gapStart.low=100;g.gapList.base.high=0;g.gapList.base.low=200;g.gapList.numBits=uint32_t(32*w);for(size_t i=0;i<w;++i)g.gapList.bitmap.push_back(0xB0000000u+uint32_t(i));return g;}
static B tail(const SubmsgGap_t& g){B t=be32(g.gapList.numBits);for(uint32_t w:g.gapList.bitmap)t=cat(t,be32(w));return t;}
static B body(const SubmsgGap_t& g){B b(g.readerId.value.begin(),g.readerId.value.end());b=cat(b,B(g.writerId.value.begin(),g.writerId.value.end()));b=cat(cat(b,encSN(g.gapStart)),cat(encSN(g.gapList.base),tail(g)));return b;}
static B submsg(SubmsgGap_t g,uint32_t cap=RTPSMESSAGE_MAX_SIZE){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createSubmessageGap(&m,&g);return bytes(m);}
static octet flagsE(bool E){SubmsgGap_t g=sample(E,0);Endianness_t e=BIGEND;for(bool& f:g.SubmessageHeader.flags)f=false;for(int i=0;i<8;++i)C::gapFlagStep(&g,&e);return g.SubmessageHeader.flagsOctet();}
int main() {
    const bool tf[2]={false,true};
    // s1: body=readerId(4)+writerId(4)+gapStart(8)+gapList = 24+tail octets.
    for(size_t w=0;w<3;++w){SubmsgGap_t g=sample(true,w);CHECK(submsg(g).size()-4==24+tail(g).size());}
    {B s=submsg(sample(true,2));CHECK((B(s.begin()+4,s.begin()+12)==B{1,2,3,7,4,5,6,2}));}
    // s2: body serialised into fresh BIGEND buffer before flags; octets do not depend on endiannessFlag.
    {B b1=submsg(sample(true,1)),b0=submsg(sample(false,1));CHECK(B(b1.begin()+4,b1.end())==B(b0.begin()+4,b0.end()));}
    // s3: flags reset to 0; loop 8 times ORing BIT(0) when endiannessFlag. Gap has no other flag.
    for(bool E:tf){octet v=octet(E?1:0);CHECK(flagsE(E)==v);CHECK(submsg(sample(E,0))[1]==v);}
    for(bool E:tf)CHECK(flagsE(E)<2);
    for(bool E:tf){SubmsgGap_t g=sample(E,0);for(bool& f:g.SubmessageHeader.flags)f=true;CHECK(submsg(g)[1]==octet(E?1:0));}
    for(bool E:tf){SubmsgGap_t one=sample(E,0),eight=sample(E,0);Endianness_t e1=BIGEND,e8=BIGEND;C::gapFlagStep(&one,&e1);for(int i=0;i<8;++i)C::gapFlagStep(&eight,&e8);CHECK(one.SubmessageHeader.flagsOctet()==eight.SubmessageHeader.flagsOctet()&&e1==e8);}
    // s4: endiannessFlag declares BIGEND; otherwise LITTLEEND.
    for(bool E:tf){SubmsgGap_t g=sample(E,0);Endianness_t e=BIGEND;for(int i=0;i<8;++i)C::gapFlagStep(&g,&e);CHECK(e==(E?BIGEND:LITTLEEND));}
    {SubmsgGap_t g=sample(true,0);Endianness_t e=LITTLEEND;C::gapFlagStep(&g,&e);CHECK(g.SubmessageHeader.flagsOctet()%2==1&&e==BIGEND);}
    // s5: submessage header=caller's submessageId, flags, body length.
    {SubmsgGap_t g=sample(true,0);g.SubmessageHeader.submessageId=0x55;CHECK(submsg(g)[0]==0x55);CHECK(submsg(sample(true,0))[0]==SUBMSG_GAP);}
    {SubmsgGap_t g=sample(true,2);B s=submsg(g);size_t n=body(g).size();CHECK(s[2]==octet(n/256%256)&&s[3]==octet(n%256));}
    {SubmsgGap_t g=sample(false,1);CHECK(submsg(g).size()==4+body(g).size());}
    // s6: reference 4-octet buffer refuses body; reference 20-octet message refuses submessage.
    for(size_t w=0;w<3;++w){SubmsgGap_t g=sample(true,w);size_t n=body(g).size();CHECK((submsg(g,RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)==B{SUBMSG_GAP,1,octet(n/256),octet(n%256)}));}
    GuidPrefix_t gp;for(int i=0;i<12;++i)gp.value[i]=octet(0x60+i);
    const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gp.value.begin(),gp.value.end()));
    auto msg=[&](SubmsgGap_t g,uint32_t cap){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createMessageGap(&m,gp,&g);return bytes(m);};
    for(size_t w=0;w<3;++w)CHECK(msg(sample(true,w),RTPSMESSAGE_HEADER_SIZE)==rtps);
    // s7: with enough capacity: message=header++submessage++body, 48+tail octets.
    {SubmsgGap_t g=sample(false,1);size_t n=body(g).size();CHECK(submsg(g,uint32_t(4+n))==cat(B{SUBMSG_GAP,0,octet(n/256),octet(n%256)},body(g)));}
    for(size_t w=0;w<4;++w){SubmsgGap_t g=sample(true,w);CHECK(msg(g,RTPSMESSAGE_MAX_SIZE).size()==48+tail(g).size());}
    DONE();
}

// Unit udd8b2335bf — AckNackSubmessage.lean (20 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator; using B=std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static B be32(uint32_t v){return B{octet(v>>24),octet(v>>16),octet(v>>8),octet(v)};}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static B encSN(const SequenceNumber_t& s){return cat(be32(uint32_t(s.high)),be32(s.low));}
static SubmsgAcknack_t sample(bool E,bool F,size_t w){
    SubmsgAcknack_t a;a.endiannessFlag=E;a.finalFlag=F;
    a.readerId=EntityId_t(1,2,3,7);a.writerId=EntityId_t(4,5,6,2);
    a.readerSNState.base.high=3;a.readerSNState.base.low=0x01020304;
    a.readerSNState.numBits=uint32_t(32*w);
    for(size_t i=0;i<w;++i)a.readerSNState.bitmap.push_back(0xA0000000u+uint32_t(i));
    a.count=-5;return a;}
static B tail(const SubmsgAcknack_t& a){B t=be32(a.readerSNState.numBits);for(uint32_t w:a.readerSNState.bitmap)t=cat(t,be32(w));return t;}
static B body(const SubmsgAcknack_t& a){B b(a.readerId.value.begin(),a.readerId.value.end());b=cat(b,B(a.writerId.value.begin(),a.writerId.value.end()));b=cat(cat(b,encSN(a.readerSNState.base)),tail(a));return cat(b,be32(uint32_t(a.count)));}
static B submsg(SubmsgAcknack_t a,uint32_t cap=RTPSMESSAGE_MAX_SIZE){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createSubmessageAcknack(&m,&a);return bytes(m);}
static octet flagsEF(bool E,bool F){SubmsgAcknack_t a=sample(E,F,0);Endianness_t e=BIGEND;for(bool& f:a.SubmessageHeader.flags)f=false;for(int i=0;i<8;++i)C::acknackFlagStep(&a,&e);return a.SubmessageHeader.flagsOctet();}
int main() {
    const bool tf[2]={false,true};
    // s1: body=readerId(4)+writerId(4)+readerSNState+count(4)=20+tail octets.
    for(size_t w=0;w<3;++w){SubmsgAcknack_t a=sample(true,false,w);CHECK(submsg(a).size()-4==20+tail(a).size());}
    {B s=submsg(sample(true,true,1));CHECK((B(s.begin()+4,s.begin()+12)==B{1,2,3,7,4,5,6,2}));}
    // s2: body serialised into fresh BIGEND buffer before flags; octets do not depend on endiannessFlag.
    {B b1=submsg(sample(true,false,1)),b0=submsg(sample(false,false,1));CHECK(B(b1.begin()+4,b1.end())==B(b0.begin()+4,b0.end()));}
    // s3: flags reset to 0; loop 8 times ORing BIT(0)=E BIT(1)=F; idempotent; no bit above 1.
    for(bool E:tf)for(bool F:tf){octet v=octet((E?1:0)+(F?2:0));CHECK(flagsEF(E,F)==v);CHECK(submsg(sample(E,F,0))[1]==v);}
    for(bool E:tf)for(bool F:tf)CHECK(flagsEF(E,F)<4);
    for(bool E:tf)for(bool F:tf){SubmsgAcknack_t a=sample(E,F,0);for(bool& f:a.SubmessageHeader.flags)f=true;CHECK(submsg(a)[1]==octet((E?1:0)+(F?2:0)));}
    for(bool E:tf)for(bool F:tf){SubmsgAcknack_t one=sample(E,F,0),eight=sample(E,F,0);Endianness_t e1=BIGEND,e8=BIGEND;C::acknackFlagStep(&one,&e1);for(int i=0;i<8;++i)C::acknackFlagStep(&eight,&e8);CHECK(one.SubmessageHeader.flagsOctet()==eight.SubmessageHeader.flagsOctet()&&e1==e8);}
    // s4: endiannessFlag declares BIGEND; otherwise LITTLEEND (opposite of receiver's reading of bit 0).
    for(bool E:tf)for(bool F:tf){SubmsgAcknack_t a=sample(E,F,0);Endianness_t e=BIGEND;for(int i=0;i<8;++i)C::acknackFlagStep(&a,&e);CHECK(e==(E?BIGEND:LITTLEEND));}
    for(bool F:tf){SubmsgAcknack_t a=sample(true,F,0);Endianness_t e=LITTLEEND;C::acknackFlagStep(&a,&e);CHECK(a.SubmessageHeader.flagsOctet()%2==1&&e==BIGEND);}
    // s5: submessage header=caller's submessageId (not overwritten), flags, body length (big-endian 16 bits).
    {SubmsgAcknack_t a=sample(true,false,0);a.SubmessageHeader.submessageId=0x44;CHECK(submsg(a)[0]==0x44);CHECK(submsg(sample(true,false,0))[0]==SUBMSG_ACKNACK);}
    {SubmsgAcknack_t a=sample(true,true,3);B s=submsg(a);size_t n=body(a).size();CHECK(s[2]==octet(n/256%256)&&s[3]==octet(n%256));}
    {SubmsgAcknack_t a=sample(false,true,1);CHECK(submsg(a).size()==4+body(a).size());}
    // s6: createSubmessageHeader sizes buffer to 4 octets; body append refused; reference is 4-octet header.
    for(size_t w=0;w<3;++w){SubmsgAcknack_t a=sample(true,true,w);size_t n=body(a).size();CHECK((submsg(a,RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)==B{SUBMSG_ACKNACK,3,octet(n/256),octet(n%256)}));}
    // s7: with enough capacity: message=header++submessage++body, 44+tail octets;
    //   createHeader sizes to 20 so reference message is only the RTPS header.
    {SubmsgAcknack_t a=sample(false,true,1);size_t n=body(a).size();CHECK(submsg(a,uint32_t(4+n))==cat(B{SUBMSG_ACKNACK,2,octet(n/256),octet(n%256)},body(a)));}
    GuidPrefix_t gp;for(int i=0;i<12;++i)gp.value[i]=octet(0x50+i);
    const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gp.value.begin(),gp.value.end()));
    auto msg=[&](SubmsgAcknack_t a,uint32_t cap){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createMessageAcknack(&m,gp,&a);return bytes(m);};
    for(size_t w=0;w<3;++w)CHECK(msg(sample(true,false,w),RTPSMESSAGE_HEADER_SIZE)==rtps);
    for(size_t w=0;w<4;++w){SubmsgAcknack_t a=sample(false,true,w);CHECK(msg(a,RTPSMESSAGE_MAX_SIZE).size()==44+tail(a).size());}
    DONE();
}

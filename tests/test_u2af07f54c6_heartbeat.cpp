// Unit u2af07f54c6 — HeartbeatSubmessage.lean (21 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator; using B=std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static B be32(uint32_t v){return B{octet(v>>24),octet(v>>16),octet(v>>8),octet(v)};}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static B encSN(const SequenceNumber_t& s){return cat(be32(uint32_t(s.high)),be32(s.low));}
static SubmsgHeartbeat_t sample(bool E,bool F,bool L){SubmsgHeartbeat_t h;h.endiannessFlag=E;h.finalFlag=F;h.livelinessFlag=L;h.readerId=EntityId_t(1,2,3,7);h.writerId=EntityId_t(4,5,6,2);h.firstSN.high=0;h.firstSN.low=1;h.lastSN.high=0;h.lastSN.low=10;h.count=7;return h;}
static B body(const SubmsgHeartbeat_t& h){B b(h.readerId.value.begin(),h.readerId.value.end());b=cat(b,B(h.writerId.value.begin(),h.writerId.value.end()));b=cat(cat(b,encSN(h.firstSN)),cat(encSN(h.lastSN),be32(uint32_t(h.count))));return b;}
static B submsg(SubmsgHeartbeat_t h,uint32_t cap=RTPSMESSAGE_MAX_SIZE){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createSubmessageHeartbeat(&m,&h);return bytes(m);}
static octet flagsEFL(bool E,bool F,bool L){SubmsgHeartbeat_t h=sample(E,F,L);Endianness_t e=BIGEND;for(bool& f:h.SubmessageHeader.flags)f=false;for(int i=0;i<8;++i)C::heartbeatFlagStep(&h,&e);return h.SubmessageHeader.flagsOctet();}
int main() {
    const bool tf[2]={false,true};
    // s1: body=readerId(4)+writerId(4)+firstSN(8)+lastSN(8)+count(4) = always 28 octets.
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(submsg(sample(E,F,L)).size()-4==28);
    {B s=submsg(sample(true,false,false));CHECK((B(s.begin()+4,s.begin()+12)==B{1,2,3,7,4,5,6,2}));}
    // s2: body serialised into fresh BIGEND buffer before flags; octets do not depend on endiannessFlag.
    {B b1=submsg(sample(true,false,false)),b0=submsg(sample(false,false,false));CHECK(B(b1.begin()+4,b1.end())==B(b0.begin()+4,b0.end()));}
    // s3: flags reset to 0; loop 8 times ORing BIT(0)=E BIT(1)=F BIT(2)=L; idempotent; no bit above 2.
    for(bool E:tf)for(bool F:tf)for(bool L:tf){octet v=octet((E?1:0)+(F?2:0)+(L?4:0));CHECK(flagsEFL(E,F,L)==v);CHECK(submsg(sample(E,F,L))[1]==v);}
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(flagsEFL(E,F,L)<8);
    for(bool E:tf)for(bool F:tf)for(bool L:tf){SubmsgHeartbeat_t h=sample(E,F,L);for(bool& f:h.SubmessageHeader.flags)f=true;CHECK(submsg(h)[1]==octet((E?1:0)+(F?2:0)+(L?4:0)));}
    for(bool E:tf)for(bool F:tf)for(bool L:tf){SubmsgHeartbeat_t one=sample(E,F,L),eight=sample(E,F,L);Endianness_t e1=BIGEND,e8=BIGEND;C::heartbeatFlagStep(&one,&e1);for(int i=0;i<8;++i)C::heartbeatFlagStep(&eight,&e8);CHECK(one.SubmessageHeader.flagsOctet()==eight.SubmessageHeader.flagsOctet()&&e1==e8);}
    // s4: endiannessFlag declares BIGEND; otherwise LITTLEEND.
    for(bool E:tf)for(bool F:tf)for(bool L:tf){SubmsgHeartbeat_t h=sample(E,F,L);Endianness_t e=BIGEND;for(int i=0;i<8;++i)C::heartbeatFlagStep(&h,&e);CHECK(e==(E?BIGEND:LITTLEEND));}
    for(bool F:tf)for(bool L:tf){SubmsgHeartbeat_t h=sample(true,F,L);Endianness_t e=LITTLEEND;C::heartbeatFlagStep(&h,&e);CHECK(h.SubmessageHeader.flagsOctet()%2==1&&e==BIGEND);}
    // s5: submessage header=caller's submessageId, flags, body length 28.
    {SubmsgHeartbeat_t h=sample(true,false,false);h.SubmessageHeader.submessageId=0x77;CHECK(submsg(h)[0]==0x77);CHECK(submsg(sample(true,false,false))[0]==SUBMSG_HEARTBEAT);}
    for(bool E:tf)for(bool F:tf)for(bool L:tf){B s=submsg(sample(E,F,L));CHECK(s[2]==0&&s[3]==28);}
    {CHECK(submsg(sample(false,true,false)).size()==4+28);}
    // s6: reference 4-octet buffer refuses body; reference 20-octet message refuses submessage.
    for(bool E:tf)for(bool F:tf)for(bool L:tf){B s=submsg(sample(E,F,L),RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);CHECK(s.size()==4&&s[2]==0&&s[3]==28);}
    GuidPrefix_t gp;for(int i=0;i<12;++i)gp.value[i]=octet(0x70+i);
    const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gp.value.begin(),gp.value.end()));
    auto msg=[&](SubmsgHeartbeat_t h,uint32_t cap){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createMessageHeartbeat(&m,gp,&h);return bytes(m);};
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(msg(sample(E,F,L),RTPSMESSAGE_HEADER_SIZE)==rtps);
    // s7: with capacity>=52: message=header++submessage++body, exactly 52 octets.
    {SubmsgHeartbeat_t h=sample(false,true,true);CHECK(submsg(h,uint32_t(4+28))==cat(B{SUBMSG_HEARTBEAT,6,0,28},body(h)));}
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(msg(sample(E,F,L),RTPSMESSAGE_MAX_SIZE).size()==52);
    DONE();
}

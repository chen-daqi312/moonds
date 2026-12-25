// Unit u2af07f54c6 — HeartbeatSubmessage.lean (21 theorems), against createSubmessageHeartbeat /
// createMessageHeartbeat. One block per sentence from the source semantics.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator;using B=std::vector<octet>;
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
    // s1-s4
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(submsg(sample(E,F,L)).size()-4==28);
    {B b1=submsg(sample(true,false,false)),b0=submsg(sample(false,false,false));CHECK(B(b1.begin()+4,b1.end())==B(b0.begin()+4,b0.end()));}
    for(bool E:tf)for(bool F:tf)for(bool L:tf){octet v=octet((E?1:0)+(F?2:0)+(L?4:0));CHECK(flagsEFL(E,F,L)==v);}
    for(bool E:tf)for(bool F:tf)for(bool L:tf){SubmsgHeartbeat_t h=sample(E,F,L);Endianness_t e=BIGEND;for(int i=0;i<8;++i)C::heartbeatFlagStep(&h,&e);CHECK(e==(E?BIGEND:LITTLEEND));}

    // ── Sentence 5: The submessage header is the caller-supplied submessageId, the flags, and the
    //   body length 28. subHeader_id / subHeader_length_field ([0,28]) / subHeader_length
    {SubmsgHeartbeat_t h=sample(true,false,false);h.SubmessageHeader.submessageId=0x77;CHECK(submsg(h)[0]==0x77);
     CHECK(submsg(sample(true,false,false))[0]==SUBMSG_HEARTBEAT);}
    for(bool E:tf)for(bool F:tf)for(bool L:tf){B s=submsg(sample(E,F,L));CHECK(s[2]==0&&s[3]==28);}
    {CHECK(submsg(sample(false,true,false)).size()==4+28);}

    // ── Sentence 6: The reference 4-octet buffer refuses the body; the reference 20-octet message
    //   buffer refuses the submessage. Both reference outputs are the bare headers.
    //   createSubmessageRef_truncated / createMessageRef_header_only
    for(bool E:tf)for(bool F:tf)for(bool L:tf){B s=submsg(sample(E,F,L),RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);CHECK(s.size()==4&&s[2]==0&&s[3]==28);}
    GuidPrefix_t gp;for(int i=0;i<12;++i)gp.value[i]=octet(0x70+i);
    const B rtps=cat(B{'R','T','P','S',2,1,0,0},B(gp.value.begin(),gp.value.end()));
    auto message=[&](SubmsgHeartbeat_t h,uint32_t cap){CDRMessage_t m;C::initCDRMsg(&m,cap);C::createMessageHeartbeat(&m,gp,&h);return bytes(m);};
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(message(sample(E,F,L),RTPSMESSAGE_HEADER_SIZE)==rtps);

    // ── Sentence 7: With capacity ≥ 52 the message is header++submessage header++body, exactly 52 octets.
    //   createSubmessage_full / createMessage_full / createMessage_length
    {SubmsgHeartbeat_t h=sample(false,true,true);B s=submsg(h,uint32_t(4+28));
     CHECK(s==cat(B{SUBMSG_HEARTBEAT,6,0,28},body(h)));}
    for(bool E:tf)for(bool F:tf)for(bool L:tf)CHECK(message(sample(E,F,L),RTPSMESSAGE_MAX_SIZE).size()==52);

    DONE();
}

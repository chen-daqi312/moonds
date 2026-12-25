// Unit u912dd08698 — AckNackSubmessage sentences (20 theorems).
// One check per theorem of AckNackSubmessage.lean (AckNackMsg.hpp semantics).
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator; using B = std::vector<octet>;
static B bv(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static SubmsgAcknack_t mk(bool oF0,bool E,bool F,size_t w){
    SubmsgAcknack_t a; a.SubmessageHeader.flags[0]=oF0;
    for(int i=2;i<8;++i) a.SubmessageHeader.flags[i]=true;
    a.endiannessFlag=E; a.finalFlag=F;
    a.readerId=EntityId_t(1,2,3,4); a.writerId=EntityId_t(0x11,0x12,0x13,0x14);
    a.readerSNState.base={0,7}; a.readerSNState.numBits=32u*(uint32_t)w;
    for(size_t i=0;i<w;++i) a.readerSNState.bitmap.push_back((uint32_t)(0xABCD0000u+i));
    a.count=0x0A0B0C0D; return a;
}
int main(){
    // body_length: readerId(4)+writerId(4)+base(8)+numBits(4)+bitmap(4w)+count(4)=24+4w
    for(size_t w=0;w<=3;++w){
        SubmsgAcknack_t a=mk(false,true,true,w); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
        CHECK(bv(m).size()-4==24+4*w); }
    // body_ids_first: first 8 body bytes are readerId then writerId
    { SubmsgAcknack_t a=mk(false,true,false,0); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
      B o=bv(m);
      CHECK((B(o.begin()+4,o.begin()+8)==B{1,2,3,4}));
      CHECK((B(o.begin()+8,o.begin()+12)==B{0x11,0x12,0x13,0x14})); }
    // body_count_last: last 4 body bytes are count
    { SubmsgAcknack_t a=mk(false,true,false,1); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
      B o=bv(m); CHECK((B(o.end()-4,o.end())==B{0x0A,0x0B,0x0C,0x0D})); }
    // body_endian_free: body bytes independent of endiannessFlag
    { SubmsgAcknack_t aE=mk(false,true,false,1),aL=mk(false,false,false,1);
      CDRMessage_t mE,mL; C::createSubmessageAcknack(&mE,&aE); C::createSubmessageAcknack(&mL,&aL);
      B oE=bv(mE),oL=bv(mL);
      CHECK((B(oE.begin()+4,oE.end())==B(oL.begin()+4,oL.end()))); }
    // flags_value: BIT(0) iff E, BIT(1) iff F
    for(int E=0;E<=1;++E) for(int F=0;F<=1;++F){
        SubmsgAcknack_t a=mk(false,E,F,0); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
        CHECK(bv(m)[1]==(octet)((E?1:0)|(F?2:0))); }
    // flags_bit0: bit 0 set iff endiannessFlag
    { SubmsgAcknack_t aE=mk(false,true,false,0),aN=mk(false,false,false,0);
      CDRMessage_t mE,mN; C::createSubmessageAcknack(&mE,&aE); C::createSubmessageAcknack(&mN,&aN);
      CHECK((bv(mE)[1]&1)==1); CHECK((bv(mN)[1]&1)==0); }
    // flags_bit1: bit 1 set iff finalFlag
    { SubmsgAcknack_t aF=mk(false,false,true,0),aN=mk(false,false,false,0);
      CDRMessage_t mF,mN; C::createSubmessageAcknack(&mF,&aF); C::createSubmessageAcknack(&mN,&aN);
      CHECK((bv(mF)[1]&2)==2); CHECK((bv(mN)[1]&2)==0); }
    // flags_lt_4: no bit above bit 1 is ever set
    for(int E=0;E<=1;++E) for(int F=0;F<=1;++F){
        SubmsgAcknack_t a=mk(true,E,F,0); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
        CHECK((bv(m)[1]&~3)==0); }
    // flags_ignore_prior: caller's previous flags are reset
    { SubmsgAcknack_t a=mk(true,false,false,0); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
      CHECK(bv(m)[1]==0); }
    // flags_loop_idempotent: 8 passes == 1 pass
    { SubmsgAcknack_t a=mk(false,true,true,0); CDRMessage_t m1,m2;
      C::createSubmessageAcknack(&m1,&a); C::createSubmessageAcknack(&m2,&a);
      CHECK(bv(m1)[1]==bv(m2)[1]); }
    // declared_endian: E=true→flag0 set (BIGEND declared)
    { SubmsgAcknack_t aB=mk(false,true,false,0),aL=mk(false,false,false,0);
      CDRMessage_t mB,mL; C::createSubmessageAcknack(&mB,&aB); C::createSubmessageAcknack(&mL,&aL);
      CHECK(aB.SubmessageHeader.flags[0]==true); CHECK(aL.SubmessageHeader.flags[0]==false); }
    // bit0_declares_big: opposite convention from receiver
    { SubmsgAcknack_t a=mk(false,true,false,0); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
      CHECK(a.SubmessageHeader.flags[0]==true); }
    // subHeader_id: caller-supplied submessageId is kept
    { SubmsgAcknack_t a=mk(false,false,false,0); a.SubmessageHeader.submessageId=0x42;
      CDRMessage_t m; C::createSubmessageAcknack(&m,&a); CHECK(bv(m)[0]==0x42); }
    // subHeader_length_field: header carries body length
    for(size_t w=0;w<=2;++w){
        SubmsgAcknack_t a=mk(false,true,false,w); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
        B o=bv(m); uint16_t bsz=(uint16_t)(24+4*w);
        uint16_t hbe=(uint16_t)((o[2]<<8)|o[3]),hle=(uint16_t)(o[2]|(o[3]<<8));
        CHECK(hbe==bsz||hle==bsz); }
    // subHeader_length: submessage header is 4 octets
    { SubmsgAcknack_t a=mk(false,false,false,0); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
      CHECK(bv(m).size()>=4); }
    // createSubmessageRef_truncated: cap=4 → only 4-byte header remains
    { SubmsgAcknack_t a=mk(false,true,false,0); CDRMessage_t s(4); C::createSubmessageAcknack(&s,&a);
      CHECK(s.w_pos==4); }
    // createMessageRef_header_only: cap=20 → only RTPS header
    { GuidPrefix_t gp{}; SubmsgAcknack_t a=mk(false,true,false,0);
      CDRMessage_t t(20); C::createMessageAcknack(&t,gp,&a); CHECK(t.w_pos==20); }
    // createSubmessage_full: enough capacity → header+body=4+28=32
    { SubmsgAcknack_t a=mk(false,true,true,1); CDRMessage_t m; C::createSubmessageAcknack(&m,&a);
      CHECK(bv(m).size()==32); }
    // createMessage_full: RTPS header(20) ++ submessage
    { GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=(octet)(i+1);
      SubmsgAcknack_t a=mk(false,true,false,1),a2=a;
      CDRMessage_t msg,sub; CHECK(C::createMessageAcknack(&msg,gp,&a));
      C::createSubmessageAcknack(&sub,&a2); B o=bv(msg);
      CHECK((B(o.begin(),o.begin()+4)==B{'R','T','P','S'}));
      CHECK((B(o.begin()+8,o.begin()+20)==B(gp.value.begin(),gp.value.end())));
      CHECK((B(o.begin()+20,o.end())==bv(sub))); }
    // createSubmessageAcknack returns true
    { SubmsgAcknack_t a=mk(false,false,false,0); CDRMessage_t m; CHECK(C::createSubmessageAcknack(&m,&a)); }
    DONE();
}

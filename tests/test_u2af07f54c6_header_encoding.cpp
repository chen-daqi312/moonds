// Unit u2af07f54c6 — RtpsHeaderEncoding.lean (13 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}

int main() {
    // s1-s3 condensed
    { GuidPrefix_t gp; for (int i=0;i<12;++i) gp.value[i]=octet(0x50+i);
      Header_t h; h.guidPrefix=gp; CDRMessage_t m; C::initCDRMsg(&m,512); C::createHeader(&m,&h);
      B b=bytes(m); CHECK(b.size()==20); CHECK(b[0]=='R'); }
    { GuidPrefix_t gp{}; Header_t h; h.guidPrefix=gp; CDRMessage_t m; C::createHeader(&m,&h);
      uint16_t p=m.w_pos; octet x=0xAA; C::addData(&m,&x,1); CHECK(m.w_pos==p); }
    { CDRMessage_t m; C::initCDRMsg(&m,512); SubmessageHeader_t sh; sh.submessageId=0x06;
      sh.flags[0]=true; C::createSubmessageHeader(&m,&sh,300);
      B b=bytes(m); CHECK(b.size()==4&&b[0]==0x06&&b[1]==1&&b[2]==1&&b[3]==44); }

    // ── Sentence 4: The try/catch(int) blocks never fire because no add* throws,
    //   so both createHeader and createSubmessageHeader always return true. create_returns_true
    { GuidPrefix_t gp{}; Header_t h; h.guidPrefix=gp;
      CDRMessage_t m; bool ok=C::createHeader(&m,&h); CHECK(ok);
      CDRMessage_t m2; C::initCDRMsg(&m2,512);
      SubmessageHeader_t sh; ok=C::createSubmessageHeader(&m2,&sh,0); CHECK(ok); }

    DONE();
}

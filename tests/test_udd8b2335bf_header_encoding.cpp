// Unit udd8b2335bf — RtpsHeaderEncoding.lean (13 theorems).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator; using B=std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
int main() {
    // s1: createHeader writes magic+version+vendor+prefix; msg->length=20.
    { GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=octet(0x50+i);
      Header_t h; h.guidPrefix=gp; CDRMessage_t m; C::initCDRMsg(&m,512); C::createHeader(&m,&h);
      B b=bytes(m); CHECK(b.size()==20);
      CHECK(b[0]=='R'&&b[1]=='T'&&b[2]=='P'&&b[3]=='S');
      CHECK(b[4]==2&&b[5]==1&&b[6]==0&&b[7]==0);
      for(int i=0;i<12;++i) CHECK(b[8+i]==octet(0x50+i)); CHECK(m.length==20); }
    // s2: The header buffer is exactly full: any later non-empty append is refused.
    { GuidPrefix_t gp{}; Header_t h; h.guidPrefix=gp; CDRMessage_t m; C::createHeader(&m,&h);
      uint16_t p=m.w_pos; octet x=0xAA; C::addData(&m,&x,1); CHECK(m.w_pos==p); }
    // s3: createSubmessageHeader writes id, flags, uint16 size; buffer is then exactly full.
    { CDRMessage_t m; C::initCDRMsg(&m,512); SubmessageHeader_t sh; sh.submessageId=0x06; sh.flags[0]=true;
      C::createSubmessageHeader(&m,&sh,300); B b=bytes(m);
      CHECK(b.size()==4&&b[0]==0x06&&b[1]==1&&b[2]==1&&b[3]==44);
      CDRMessage_t m2; C::initCDRMsg(&m2,RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
      C::createSubmessageHeader(&m2,&sh,300); uint16_t p2=m2.w_pos;
      octet x=0xBB; C::addData(&m2,&x,1); CHECK(m2.w_pos==p2); }
    // s4: The try/catch(int) blocks never fire; both functions always return true.
    { GuidPrefix_t gp{}; Header_t h; h.guidPrefix=gp; CDRMessage_t m; CHECK(C::createHeader(&m,&h));
      CDRMessage_t m2; C::initCDRMsg(&m2,512); SubmessageHeader_t sh; CHECK(C::createSubmessageHeader(&m2,&sh,0)); }
    // s5: DEFAULT_ENDIAN is host endianness; fresh CDRMessage_t is BIGEND; size always big-endian.
    { CDRMessage_t m; C::initCDRMsg(&m,512); m.msg_endian=BIGEND;
      SubmessageHeader_t sh; C::createSubmessageHeader(&m,&sh,0x0102);
      B b=bytes(m); CHECK(b[2]==0x01&&b[3]==0x02);
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__==__ORDER_BIG_ENDIAN__)
      CHECK(DEFAULT_ENDIAN==BIGEND);
#else
      CHECK(DEFAULT_ENDIAN==LITTLEEND);
#endif
    }
    DONE();
}

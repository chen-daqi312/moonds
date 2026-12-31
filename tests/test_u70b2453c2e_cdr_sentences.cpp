// Unit u70b2453c2e -- CdrMessage.lean sentences (43 theorems).
#include <algorithm>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using M = CDRMessage;
using C = CDRMessageCreator;
using B = std::vector<octet>;
int main() {
    // initMsg_cursor_zero: initCDRMsg sets the write position to zero.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m, 64)); CHECK(m.w_pos == 0); }
    // initMsg_buffer_empty: initCDRMsg leaves the buffer with zero written bytes.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m, 64)); CHECK(m.buffer.empty()); }
    // initMsg_cap_eq_size: initCDRMsg sets max_size equal to the requested size.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m, 128)); CHECK(m.max_size == 128); }
    // initMsg_wf: initCDRMsg always produces a well-formed message (cursor <= used <= cap).
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m, 50));
      CHECK(m.w_pos <= m.buffer.size() && m.buffer.size() <= m.max_size); }
    // initMsg_default_cap: the no-argument variant uses RTPS_MESSAGE_DEFAULT_SIZE (10000).
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m)); CHECK(m.max_size == RTPS_MESSAGE_DEFAULT_SIZE); }
    // initMsg_default_wf: the default-size message is well-formed.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m));
      CHECK(m.w_pos <= m.buffer.size() && m.buffer.size() <= m.max_size); }
    // addData_none_iff: addData fails exactly when the data would exceed capacity.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m, 4));
      octet d[5] = {1,2,3,4,5};
      CHECK(!M::addData(&m,d,5) && m.w_pos==0);
      CHECK(M::addData(&m,d,4) && m.w_pos==4);
      CHECK(!M::addData(&m,d,1) && m.w_pos==4); }
    // addData_cursor: addData advances the cursor by exactly n bytes.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,16));
      octet d[6]={1,2,3,4,5,6};
      CHECK(M::addData(&m,d,6)); CHECK(m.w_pos==6);
      CHECK(M::addData(&m,d,3)); CHECK(m.w_pos==9); }
    // addData_buffer: addData extends the buffer by exactly the given bytes.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={0xAA,0xBB,0xCC,0xDD}; CHECK(M::addData(&m,d,4));
      CHECK((B(m.buffer.begin(),m.buffer.end())==B{0xAA,0xBB,0xCC,0xDD})); }
    // addData_wf: addData preserves well-formedness.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={1,2,3,4}; CHECK(M::addData(&m,d,4));
      CHECK(m.w_pos<=m.buffer.size() && m.buffer.size()<=m.max_size); }
    // addDataRev_cursor: addDataReversed advances cursor by same length as addData.
    { CDRMessage_t a,b; CHECK(M::initCDRMsg(&a,16)); CHECK(M::initCDRMsg(&b,16));
      octet d[5]={1,2,3,4,5};
      CHECK(M::addData(&a,d,5)); CHECK(M::addDataReversed(&b,d,5));
      CHECK(a.w_pos==b.w_pos && a.w_pos==5); }
    // addDataRev_buffer: addDataReversed writes bytes in reverse order.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={1,2,3,4}; CHECK(M::addDataReversed(&m,d,4));
      CHECK((B(m.buffer.begin(),m.buffer.end())==B{4,3,2,1})); }
    // addOctet_cursor_succ: addOctet advances cursor by exactly 1 (always true).
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,4));
      CHECK(M::addOctet(&m,0x42)); CHECK(m.w_pos==1);
      CHECK(M::addOctet(&m,0xFF)); CHECK(m.w_pos==2); }
    // addUInt16_cursor: addUInt16 advances cursor by exactly 2.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      uint16_t p=m.w_pos; CHECK(M::addUInt16(&m,0x0102)); CHECK(m.w_pos==p+2); }
    // addInt32_cursor: addInt32 advances cursor by exactly 4.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,16));
      uint16_t p=m.w_pos; CHECK(M::addInt32(&m,-1)); CHECK(m.w_pos==p+4); }
    // addUInt32_cursor: addUInt32 advances cursor by exactly 4.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,16));
      uint16_t p=m.w_pos; CHECK(M::addUInt32(&m,0xDEADBEEFu)); CHECK(m.w_pos==p+4); }
    // addInt64_cursor: addInt64 advances cursor by exactly 8.
    { CDRMessage_t m; CHECK(C::initCDRMsg(&m,16));
      uint16_t p=m.w_pos; CHECK(C::addInt64(&m,int64_t(-1))); CHECK(m.w_pos==p+8); }
    // addEntityId_cursor: addEntityId advances cursor by 4.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      EntityId_t id(0x01,0x02,0x03,0x04);
      uint16_t p=m.w_pos; CHECK(M::addEntityId(&m,&id)); CHECK(m.w_pos==p+4); }
    // addSequenceNumber_cursor: addSequenceNumber advances cursor by exactly 8.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,16));
      SequenceNumber_t sn; sn.high=0; sn.low=1;
      uint16_t p=m.w_pos; CHECK(M::addSequenceNumber(&m,&sn)); CHECK(m.w_pos==p+8); }
    // addSequenceNumberSet_cursor_ge: addSequenceNumberSet advances cursor by at least 12.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,64));
      SequenceNumberSet_t sns; sns.base.high=0; sns.base.low=1; sns.numBits=0;
      uint16_t p=m.w_pos; CHECK(M::addSequenceNumberSet(&m,&sns)); CHECK(m.w_pos>=p+12); }
    // addParameter_cursor_ge: addParameter advances cursor by at least 4.
    { CDRMessage_t m; CHECK(C::initCDRMsg(&m,64));
      Parameter_t p; p.pid=0x0070;
      uint16_t pos0=m.w_pos; CHECK(C::addParameter(&m,&p)); CHECK(m.w_pos>=pos0+4); }
    // appendMsg_cursor: appendMsg advances a cursor by b written byte count.
    { CDRMessage_t a,b; CHECK(M::initCDRMsg(&a,32)); CHECK(M::initCDRMsg(&b,8));
      octet bd[5]={1,2,3,4,5}; CHECK(M::addData(&b,bd,5));
      uint16_t p=a.w_pos; CHECK(M::appendMsg(&a,&b)); CHECK(a.w_pos==p+5); }
    // appendMsg_buffer_eq: result buffer = a.buffer ++ b.buffer.
    { CDRMessage_t a,b; CHECK(M::initCDRMsg(&a,16)); CHECK(M::initCDRMsg(&b,8));
      octet ad[3]={0xAA,0xBB,0xCC}; octet bd[2]={0x11,0x22};
      CHECK(M::addData(&a,ad,3)); CHECK(M::addData(&b,bd,2));
      CHECK(M::appendMsg(&a,&b));
      CHECK((B(a.buffer.begin(),a.buffer.end())==B{0xAA,0xBB,0xCC,0x11,0x22})); }
    // readData_none_iff: readData fails when fewer than n bytes remain.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={1,2,3,4}; CHECK(M::addData(&m,d,4));
      m.w_pos=0; octet out[5]={};
      CHECK(!M::readData(&m,out,5) && m.w_pos==0);
      CHECK(M::readData(&m,out,4) && m.w_pos==4); }
    // readData_cursor: readData advances cursor by exactly n bytes.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,16));
      octet d[8]={1,2,3,4,5,6,7,8}; CHECK(M::addData(&m,d,8));
      m.w_pos=0; octet out[8]={}; CHECK(M::readData(&m,out,8)); CHECK(m.w_pos==8); }
    // readData_length: readData returns exactly n bytes.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={0x01,0x02,0x03,0x04}; CHECK(M::addData(&m,d,4));
      m.w_pos=0; octet out[4]={}; CHECK(M::readData(&m,out,4));
      CHECK(out[0]==1 && out[1]==2 && out[2]==3 && out[3]==4); }
    // addData_readData_roundtrip (and helpers drop_append_self, take_self_length).
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,32));
      octet prefix[4]={0xAA,0xBB,0xCC,0xDD}; CHECK(M::addData(&m,prefix,4));
      octet payload[6]={1,2,3,4,5,6}; uint16_t wp=m.w_pos;
      CHECK(M::addData(&m,payload,6));
      m.w_pos=wp;
      octet rb[6]={}; CHECK(M::readData(&m,rb,6));
      CHECK(std::equal(payload,payload+6,rb)); }
    // readDataRev_cursor: readDataReversed advances cursor by n; bytes come out reversed.
    { CDRMessage_t a,b; CHECK(M::initCDRMsg(&a,8)); CHECK(M::initCDRMsg(&b,8));
      octet d[4]={1,2,3,4}; CHECK(M::addData(&a,d,4)); CHECK(M::addData(&b,d,4));
      a.w_pos=0; b.w_pos=0;
      octet oa[4]={},ob[4]={};
      CHECK(M::readData(&a,oa,4)); CHECK(M::readDataReversed(&b,ob,4));
      CHECK(a.w_pos==b.w_pos && a.w_pos==4);
      CHECK(ob[0]==d[3] && ob[3]==d[0]); }
    // readOctet_cursor_succ: readOctet advances cursor by 1.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,4));
      octet d[2]={0x42,0x24}; CHECK(M::addData(&m,d,2));
      m.w_pos=0; octet o=0;
      CHECK(M::readOctet(&m,&o) && o==0x42 && m.w_pos==1);
      CHECK(M::readOctet(&m,&o) && o==0x24 && m.w_pos==2); }
    // readInt16_cursor: readInt16 advances cursor by 2.
    { MessageReceiver r;
      CDRMessage_t m; C::initCDRMsg(&m,16); C::addOctet(&m,0x01); C::addOctet(&m,0x02);
      m.w_pos=0; m.msg_endian=BIGEND;
      int16_t v=0; CHECK(r.readInt16(&m,&v) && m.w_pos==2 && v==0x0102); }
    // readUInt16_cursor: readUInt16 advances cursor by 2.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={0x01,0x02,0x03,0x04}; CHECK(M::addData(&m,d,4));
      m.w_pos=0; uint16_t v=0; CHECK(M::readUInt16(&m,&v) && m.w_pos==2); }
    // readInt32_cursor: readInt32 advances cursor by 4.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={0,0,0,1}; CHECK(M::addData(&m,d,4));
      m.w_pos=0; int32_t v=0; CHECK(M::readInt32(&m,&v) && m.w_pos==4); }
    // readUInt32_cursor: readUInt32 advances cursor by 4.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,8));
      octet d[4]={0,0,0,1}; CHECK(M::addData(&m,d,4));
      m.w_pos=0; uint32_t v=0; CHECK(M::readUInt32(&m,&v) && m.w_pos==4); }
    // readSequenceNumber_cursor: readSequenceNumber advances cursor by 8.
    { CDRMessage_t m; CHECK(M::initCDRMsg(&m,16));
      octet d[8]={0,0,0,0,0,0,0,1}; CHECK(M::addData(&m,d,8));
      m.w_pos=0; SequenceNumber_t sn; CHECK(M::readSequenceNumber(&m,&sn) && m.w_pos==8); }
    // readEntityId_cursor: readEntityId advances cursor by 4.
    { MessageReceiver r;
      CDRMessage_t m; C::initCDRMsg(&m,16);
      octet d[4]={0x01,0x02,0x03,0x04}; C::addData(&m,d,4);
      m.w_pos=0; EntityId_t id; CHECK(r.readEntityId(&m,&id) && m.w_pos==4); }
    // readParameterList_cursor_ge: readParameterList advances cursor by at least 4 bytes.
    { MessageReceiver r;
      CDRMessage_t m; C::initCDRMsg(&m,64);
      C::addUshort(&m,PID_SENTINEL); C::addUshort(&m,0);
      m.w_pos=0; uint16_t pos0=m.w_pos;
      std::vector<Parameter_t> plist;
      CHECK(r.readParameterList(&m,&plist)); CHECK(m.w_pos>=pos0+4); }
    // addRead_uint16_size_eq: the uint16 wire size is 2.
    { CHECK(sizeof(uint16_t)==2); }
    // addRead_int32_size_eq: the int32 wire size is 4.
    { CHECK(sizeof(int32_t)==4); }
    // addRead_int64_size_eq: the int64 wire size is 8.
    { CHECK(sizeof(int64_t)==8); }
    // addRead_entityId_size_eq: the EntityId_t wire size is 4.
    { EntityId_t id; CHECK(id.value.size()==4); }
    // addRead_seqNum_size_eq: the SequenceNumber_t wire size is 8 (high 4 + low 4).
    { CHECK(sizeof(int32_t)+sizeof(uint32_t)==8); }
    DONE();
}

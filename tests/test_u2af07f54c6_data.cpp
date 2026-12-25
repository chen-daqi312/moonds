// Unit u2af07f54c6 — DataSubmessageSerialization.lean (60 theorems), against
// createSubmessageData / createMessageData. One block per sentence from the source semantics.
#include <vector>
#include <cstdint>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator;using B=std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static B cat(B a,const B& b){a.insert(a.end(),b.begin(),b.end());return a;}
static SubmsgData_t makeData(bool f0,bool f1,bool f2,bool f3,const B& payload={},const std::vector<Parameter_t>& qos={}){
    SubmsgData_t d;d.SubmessageHeader.flags[0]=f0;d.SubmessageHeader.flags[1]=f1;d.SubmessageHeader.flags[2]=f2;d.SubmessageHeader.flags[3]=f3;
    d.readerId=EntityId_t(1,2,3,7);d.writerId=EntityId_t(4,5,6,2);d.serializedPayload.assign(payload.begin(),payload.end());d.inlineQos=qos;return d;}
static B submsgBytes(SubmsgData_t d){CDRMessage_t m;C::initCDRMsg(&m,RTPSMESSAGE_MAX_SIZE);C::createSubmessageData(&m,&d);return bytes(m);}

int main() {
    // s1-s12 condensed
    {B s=submsgBytes(makeData(true,false,false,false));CHECK(s.size()==4+12);CHECK(s[6]==0&&s[7]==16);}
    {Parameter_t p;p.pid=0x000F;p.value={0xCC};B s=submsgBytes(makeData(true,true,false,false,{},{p}));size_t base=4+12+5;CHECK(s[base]==0x00&&s[base+1]==0x01);}
    {B payload={0x01,0x02};bool f0=(DEFAULT_ENDIAN==BIGEND);B s=submsgBytes(makeData(f0,false,true,false,payload));CHECK((B(s.end()-2,s.end())==payload));}
    {SubmsgData_t d1=makeData(true,false,false,false),d2=makeData(true,false,false,false);d2.writerSN.high=99;CHECK(submsgBytes(d1)==submsgBytes(d2));}

    // ── Sentence 13: The boolean fields are not consulted; only the header flags decide the layout.
    //   body_ignores_bool_fields
    {SubmsgData_t d1=makeData(true,true,true,false,{0xDE},{});
     SubmsgData_t d2=d1;d2.endiannessFlag=false;d2.inlineQosFlag=false;d2.dataFlag=false;d2.keyFlag=true;
     CHECK(submsgBytes(d1)==submsgBytes(d2));}

    // ── Sentence 14: The submessage header is written with the body's w_pos as length,
    //   then the body is appended to the output message.
    //   createSubmessageData_layout / createSubmessageData_prefix
    {B payload={0xAB,0xCD};
     B s=submsgBytes(makeData(true,false,true,false,payload));
     CHECK(s[0]==DATA);CHECK(s[1]==5);                // flags: E=1, D=4
     CHECK(s[2]==0&&s[3]==14);                        // body length = 12+2=14
     CHECK(s.size()==4+14);
     CDRMessage_t m;C::initCDRMsg(&m,512);
     octet pre[3]={0x11,0x22,0x33};C::addData(&m,pre,3);
     SubmsgData_t d=makeData(true,false,false,false);C::createSubmessageData(&m,&d);
     B b=bytes(m);CHECK(b[0]==0x11&&b[1]==0x22&&b[2]==0x33);}

    // ── Sentence 15: createSubmessageData returns true. createSubmessageData_ok
    {CDRMessage_t m;C::initCDRMsg(&m,512);SubmsgData_t d=makeData(true,false,false,false);
     bool ok=C::createSubmessageData(&m,&d);CHECK(ok);}

    // ── Sentence 16: createMessageData writes the RTPS header with the given GUID prefix,
    //   then the DATA submessage. createMessageData_layout
    {GuidPrefix_t gp;for(int i=0;i<12;++i)gp.value[i]=octet(0x40+i);
     CDRMessage_t m;C::initCDRMsg(&m,512);SubmsgData_t d=makeData(true,false,false,false);
     C::createMessageData(&m,gp,&d);B b=bytes(m);
     CHECK(b[0]=='R'&&b[1]=='T'&&b[2]=='P'&&b[3]=='S');
     for(int i=0;i<12;++i)CHECK(b[8+i]==octet(0x40+i));
     CHECK(b[20]==DATA);}

    // ── Sentence 17: The DATA submessage is built in a fresh buffer and appended after the header.
    //   createMessageData_layout (second statement)
    {GuidPrefix_t gp{};CDRMessage_t m;C::initCDRMsg(&m,512);
     SubmsgData_t d=makeData(true,false,true,false,{0xEE});
     C::createMessageData(&m,gp,&d);B b=bytes(m);
     CHECK(b.size()==20+4+12+1);CHECK(b[20]==DATA);}

    // ── Sentence 18: createMessageData returns true. createMessageData_ok
    {GuidPrefix_t gp{};CDRMessage_t m;C::initCDRMsg(&m,512);
     SubmsgData_t d=makeData(true,false,false,false);
     bool ok=C::createMessageData(&m,gp,&d);CHECK(ok);}

    DONE();
}

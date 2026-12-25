// Unit u2af07f54c6 — DataSubmessageSerialization.lean (60 theorems).
#include <vector>
#include <cstdint>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C=CDRMessageCreator; using B=std::vector<octet>;
static B bytes(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static SubmsgData_t makeData(bool f0,bool f1,bool f2,bool f3,const B& payload={},const std::vector<Parameter_t>& qos={}){
    SubmsgData_t d;d.SubmessageHeader.flags[0]=f0;d.SubmessageHeader.flags[1]=f1;d.SubmessageHeader.flags[2]=f2;d.SubmessageHeader.flags[3]=f3;
    d.readerId=EntityId_t(1,2,3,7);d.writerId=EntityId_t(4,5,6,2);
    d.serializedPayload.assign(payload.begin(),payload.end());d.inlineQos=qos;return d;}
static B sub(SubmsgData_t d){CDRMessage_t m;C::initCDRMsg(&m,RTPSMESSAGE_MAX_SIZE);C::createSubmessageData(&m,&d);return bytes(m);}
int main() {
    // s1: flag 0 set→body BIGEND; flag 0 clear→LITTLEEND. Boolean fields not consulted.
    {B s0=sub(makeData(false,false,false,false)),s1=sub(makeData(true,false,false,false));
     CHECK(s0[6]==16&&s0[7]==0); CHECK(s1[6]==0&&s1[7]==16);
     SubmsgData_t d1=makeData(true,false,false,false),d2=makeData(true,false,false,false);
     d2.endiannessFlag=false;d2.inlineQosFlag=true;d2.dataFlag=true;CHECK(sub(d1)==sub(d2));}
    // s2: body starts with extra flags (zero ushort) and octetsToInlineQos.
    {B s=sub(makeData(true,false,false,false));CHECK(s[4]==0&&s[5]==0);CHECK(s[6]==0&&s[7]==16);}
    // s3: readerId then writerId follow at offsets 4 and 8 (of body = submsg+8 and submsg+12).
    {B s=sub(makeData(true,false,false,false));CHECK((B(s.begin()+8,s.begin()+12)==B{1,2,3,7}));CHECK((B(s.begin()+12,s.begin()+16)==B{4,5,6,2}));}
    // s4: These first fields take 12 bytes.
    {CHECK(sub(makeData(true,false,false,false)).size()==4+12);}
    // s5: With InlineQoS flag clear, no QoS bytes are written.
    {Parameter_t p;p.pid=0x000F;p.value={0xAA,0xBB};CHECK(sub(makeData(true,false,false,false,{},{p})).size()==4+12);}
    // s6: With InlineQoS flag set, every inline QoS parameter is written in order.
    {Parameter_t p;p.pid=0x000F;p.value={0xAA,0xBB};B s=sub(makeData(true,true,false,false,{},{p}));
     CHECK(s.size()==4+12+6+4);CHECK(s[16]==0x00&&s[17]==0x0F);CHECK(s[18]==0x00&&s[19]==0x02);CHECK(s[20]==0xAA&&s[21]==0xBB);}
    // s7: QoS list is closed by PID_SENTINEL and a zero ushort.
    {Parameter_t p;p.pid=0x000F;p.value={0xCC};B s=sub(makeData(true,true,false,false,{},{p}));
     size_t base=4+12+5;CHECK(s[base]==0x00&&s[base+1]==0x01);CHECK(s[base+2]==0x00&&s[base+3]==0x00);}
    // s8: With neither flag 2 (Data) nor flag 3 (Key), no payload is written.
    {B payload={0x01,0x02,0x03};CHECK(sub(makeData(true,false,false,false,payload)).size()==4+12);}
    // s9: Otherwise the payload is written as is when the body is DEFAULT_ENDIAN.
    {B payload={0x01,0x02,0x03};bool f0=(DEFAULT_ENDIAN==BIGEND)?true:false;
     B s=sub(makeData(f0,false,true,false,payload));CHECK((B(s.end()-3,s.end())==payload));}
    // s10: And reversed when it is not DEFAULT_ENDIAN.
    {B payload={0x01,0x02,0x03};bool f0=(DEFAULT_ENDIAN==BIGEND)?false:true;
     B s=sub(makeData(f0,false,true,false,payload));B rev(payload.rbegin(),payload.rend());
     CHECK((B(s.end()-3,s.end())==rev));CHECK(s.size()==4+12+3);}
    // s11: Body length=12 + params+4 (if InlineQoS) + payload length (if Data/Key).
    {CHECK(sub(makeData(true,false,false,false)).size()==4+12);}
    {Parameter_t p;p.pid=5;p.value={0xAA,0xBB,0xCC};CHECK(sub(makeData(true,true,false,false,{},{p})).size()==4+12+(4+3)+4);}
    {B payload={0x11,0x22};CHECK(sub(makeData(true,false,true,false,payload)).size()==4+12+2);}
    // s12: writerSN is not written by this version.
    {SubmsgData_t d1=makeData(true,false,false,false),d2=makeData(true,false,false,false);d2.writerSN.high=99;d2.writerSN.low=999;CHECK(sub(d1)==sub(d2));}
    // s13: Boolean fields not consulted; only the header flags decide the layout.
    {SubmsgData_t d1=makeData(true,true,true,false,{0xDE},{}),d2=d1;d2.endiannessFlag=false;d2.inlineQosFlag=false;d2.dataFlag=false;d2.keyFlag=true;CHECK(sub(d1)==sub(d2));}
    // s14: Submessage header written with body's w_pos as length; body appended to output.
    {B payload={0xAB,0xCD};B s=sub(makeData(true,false,true,false,payload));
     CHECK(s[0]==DATA);CHECK(s[1]==5);CHECK(s[2]==0&&s[3]==14);CHECK(s.size()==4+14);
     CDRMessage_t m;C::initCDRMsg(&m,512);octet pre[3]={0x11,0x22,0x33};C::addData(&m,pre,3);
     SubmsgData_t d=makeData(true,false,false,false);C::createSubmessageData(&m,&d);
     B b=bytes(m);CHECK(b[0]==0x11&&b[1]==0x22&&b[2]==0x33);}
    // s15: createSubmessageData returns true.
    {CDRMessage_t m;C::initCDRMsg(&m,512);SubmsgData_t d=makeData(true,false,false,false);CHECK(C::createSubmessageData(&m,&d));}
    // s16: createMessageData writes RTPS header with given GUID prefix, then the DATA submessage.
    {GuidPrefix_t gp;for(int i=0;i<12;++i)gp.value[i]=octet(0x40+i);
     CDRMessage_t m;C::initCDRMsg(&m,512);SubmsgData_t d=makeData(true,false,false,false);
     C::createMessageData(&m,gp,&d);B b=bytes(m);
     CHECK(b[0]=='R'&&b[1]=='T'&&b[2]=='P'&&b[3]=='S');for(int i=0;i<12;++i)CHECK(b[8+i]==octet(0x40+i));CHECK(b[20]==DATA);}
    // s17: DATA submessage is built in a fresh buffer and appended after the header.
    {GuidPrefix_t gp{};CDRMessage_t m;C::initCDRMsg(&m,512);SubmsgData_t d=makeData(true,false,true,false,{0xEE});
     C::createMessageData(&m,gp,&d);B b=bytes(m);CHECK(b.size()==20+4+12+1);CHECK(b[20]==DATA);}
    // s18: createMessageData returns true.
    {GuidPrefix_t gp{};CDRMessage_t m;C::initCDRMsg(&m,512);SubmsgData_t d=makeData(true,false,false,false);CHECK(C::createMessageData(&m,gp,&d));}
    DONE();
}

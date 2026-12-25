// Unit u912dd08698 — DataSubmessageSerialization sentences (60 theorems).
// One check per theorem of DataSubmessageSerialization.lean (DataSubMessage.hpp semantics).
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <algorithm>
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator; using B = std::vector<octet>;
static B bv(const CDRMessage_t& m){return B(m.buffer.begin(),m.buffer.begin()+m.w_pos);}
static B sub(const B& v,size_t f,size_t n){return B(v.begin()+f,v.begin()+f+n);}
static B u16(bool big,uint16_t v){return big?B{(octet)(v>>8),(octet)v}:B{(octet)v,(octet)(v>>8)};}
static SubmsgData_t mkd(bool f0,bool f1,bool f2,bool f3){
    SubmsgData_t d;
    d.SubmessageHeader.flags[0]=f0; d.SubmessageHeader.flags[1]=f1;
    d.SubmessageHeader.flags[2]=f2; d.SubmessageHeader.flags[3]=f3;
    d.endiannessFlag=!f0; d.inlineQosFlag=!f1; d.dataFlag=!f2; d.keyFlag=!f3;
    d.readerId=EntityId_t(1,2,3,4); d.writerId=EntityId_t(5,6,7,8);
    d.writerSN={0x11,0x22};
    d.inlineQos={Parameter_t{0x0070,{0xAA,0xBB,0xCC,0xDD}},Parameter_t{0x0071,{0xEE,0xFF}}};
    d.serializedPayload={0,1,2,3,4,5,6,7}; return d;
}
int main(){
    // u16_length: 16-bit field is 2 bytes
    { CDRMessage_t m; C::addUshort(&m,0xABCD); CHECK(m.w_pos==2); }
    // endian_flag_set: flag0=1 → BIGEND body encoding
    { SubmsgData_t d=mkd(true,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
      B o=bv(m); CHECK((sub(o,4,2)==B{0,0}));
      CHECK((sub(o,6,2)==u16(true,RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG))); }
    // endian_flag_clear: flag0=0 → LITTLEEND body encoding
    { SubmsgData_t d=mkd(false,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
      B o=bv(m); CHECK((sub(o,4,2)==B{0,0}));
      CHECK((sub(o,6,2)==u16(false,RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG))); }
    // body_starts / extra_flags_zero: extra flags (zero ushort) and octetsToInlineQos
    for(int f0=0;f0<2;++f0){
        SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        B o=bv(m); bool big=f0;
        CHECK((sub(o,4,2)==B{0,0}));
        CHECK((sub(o,6,2)==u16(big,RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG))); }
    // ids_at_offset_4: readerId at body[4..7], writerId at body[8..11]
    for(int f0=0;f0<2;++f0){
        SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        B o=bv(m); CHECK((sub(o,4+4,4)==B{1,2,3,4})); CHECK((sub(o,4+8,4)==B{5,6,7,8})); }
    // fixedPart_length: 12 bytes (extra2+otq2+reader4+writer4)
    for(int f0=0;f0<2;++f0){
        SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        CHECK(bv(m).size()==4+12); }
    // no_qos_when_flag_clear: no QoS bytes without flag 1
    for(int f0=0;f0<2;++f0){
        SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        CHECK(bv(m).size()==4+12); }
    // qos_when_flag_set: parameters written in order
    for(int f0=0;f0<2;++f0){
        bool big=f0; SubmsgData_t d=mkd(f0,true,false,false);
        CDRMessage_t m; C::createSubmessageData(&m,&d); B o=bv(m);
        B body(o.begin()+4,o.end()); size_t pos=12;
        for(const auto& p:d.inlineQos){
            CHECK(sub(body,pos,2)==u16(big,p.pid));
            CHECK(sub(body,pos+2,2)==u16(big,(uint16_t)p.value.size()));
            CHECK(sub(body,pos+4,p.value.size())==p.value);
            pos+=4+p.value.size(); } }
    // qos_ends_with_sentinel: PID_SENTINEL then zero ushort close the list
    for(int f0=0;f0<2;++f0){
        bool big=f0; SubmsgData_t d=mkd(f0,true,false,false);
        CDRMessage_t m; C::createSubmessageData(&m,&d); B o=bv(m);
        B body(o.begin()+4,o.end()); size_t qs=0;
        for(const auto& p:d.inlineQos) qs+=4+p.value.size(); qs+=4;
        size_t soff=12+qs-4;
        CHECK(sub(body,soff,2)==u16(big,PID_SENTINEL));
        CHECK((sub(body,soff+2,2)==B{0,0})); }
    // no_payload: no payload bytes without flag 2 or 3
    for(int f0=0;f0<2;++f0){
        SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        CHECK(bv(m).size()==4+12); }
    // payload_default_endian: payload as-is in DEFAULT_ENDIAN
    { bool big=(DEFAULT_ENDIAN==BIGEND); SubmsgData_t d=mkd(big,false,true,false);
      CDRMessage_t m; C::createSubmessageData(&m,&d);
      CHECK(sub(bv(m),4+12,d.serializedPayload.size())==d.serializedPayload); }
    // payload_reversed: payload reversed in opposite endian
    { bool big=(DEFAULT_ENDIAN!=BIGEND); SubmsgData_t d=mkd(big,false,true,false);
      CDRMessage_t m; C::createSubmessageData(&m,&d);
      B rev=d.serializedPayload; std::reverse(rev.begin(),rev.end());
      CHECK(sub(bv(m),4+12,rev.size())==rev); }
    // payloadPart_length: 0 without D/K, payload.size() with D or K
    for(int f0=0;f0<2;++f0) for(int dk=0;dk<4;++dk){
        bool f2=dk&1,f3=dk&2; SubmsgData_t d=mkd(f0,false,f2,f3);
        CDRMessage_t m; C::createSubmessageData(&m,&d);
        size_t exp=12+((f2||f3)?d.serializedPayload.size():0);
        CHECK(bv(m).size()==4+exp); }
    // dataBody_length: 12+(q?params+4:0)+(D|K?payload:0)
    for(int f0=0;f0<2;++f0) for(int q=0;q<2;++q) for(int dk=0;dk<4;++dk){
        bool f2=dk&1,f3=dk&2; SubmsgData_t d=mkd(f0,q,f2,f3);
        CDRMessage_t m; C::createSubmessageData(&m,&d);
        size_t ps=0; for(const auto& p:d.inlineQos) ps+=4+p.value.size();
        size_t exp=12+(q?ps+4:0)+((f2||f3)?d.serializedPayload.size():0);
        CHECK(bv(m).size()==4+exp); }
    // dataBody_minimal: no flags beyond byte order → body=12
    for(int f0=0;f0<2;++f0){
        SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        CHECK(bv(m).size()==4+12); }
    // body_ignores_writerSN: body independent of writerSN field
    { SubmsgData_t dA=mkd(true,false,false,false),dB=dA; dB.writerSN={999,888};
      CDRMessage_t mA,mB; C::createSubmessageData(&mA,&dA); C::createSubmessageData(&mB,&dB);
      CHECK(bv(mA)==bv(mB)); }
    // body_ignores_bool_fields: only header flags decide layout
    { SubmsgData_t dA=mkd(true,true,true,true),dB=dA;
      dB.endiannessFlag=true; dB.inlineQosFlag=true; dB.dataFlag=true; dB.keyFlag=true;
      CDRMessage_t mA,mB; C::createSubmessageData(&mA,&dA); C::createSubmessageData(&mB,&dB);
      B oA=bv(mA),oB=bv(mB);
      CHECK((B(oA.begin()+4,oA.end())==B(oB.begin()+4,oB.end()))); }
    // createSubmessageData_layout: header with body length, then body
    { SubmsgData_t d=mkd(true,false,true,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
      B o=bv(m); CHECK(o[0]==DATA); CHECK(o[1]==d.SubmessageHeader.flagsOctet());
      size_t bl=o.size()-4; uint16_t hl=(uint16_t)((o[2]<<8)|o[3]); CHECK(hl==bl); }
    // createSubmessageData_prefix: earlier bytes are kept
    { CDRMessage_t m; octet pre=0x55; C::addOctet(&m,pre); uint16_t p=m.w_pos;
      SubmsgData_t d=mkd(false,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(m.buffer[0]==0x55&&m.w_pos>p); }
    // createSubmessageData_ok: returns true
    { SubmsgData_t d=mkd(false,false,false,false); CDRMessage_t m; CHECK(C::createSubmessageData(&m,&d)); }
    // createMessageData_layout: msg ++ RTPS header ++ submessage header ++ body
    { GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=(octet)(0xA0+i);
      SubmsgData_t d=mkd(true,false,false,false),d2=d; CDRMessage_t out,s;
      CHECK(C::createMessageData(&out,gp,&d)); C::createSubmessageData(&s,&d2);
      B o=bv(out),sv=bv(s);
      CHECK((B(o.begin(),o.begin()+4)==B{'R','T','P','S'}));
      CHECK((B(o.begin()+8,o.begin()+20)==B(gp.value.begin(),gp.value.end())));
      CHECK((B(o.begin()+20,o.end())==sv)); }
    // createMessageData_ok: returns true
    { GuidPrefix_t gp{}; SubmsgData_t d=mkd(false,false,false,false);
      CDRMessage_t m; CHECK(C::createMessageData(&m,gp,&d)); }
    // octetsToInlineQos written at body[2..3]
    for(int f0=0;f0<2;++f0){
        bool big=f0; SubmsgData_t d=mkd(f0,false,false,false); CDRMessage_t m; C::createSubmessageData(&m,&d);
        CHECK((sub(bv(m),4+2,2)==u16(big,RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG))); }
    // body appended to output message
    { CDRMessage_t m; octet px[3]={0x11,0x22,0x33}; C::addData(&m,px,3);
      SubmsgData_t d=mkd(true,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(m.buffer[0]==0x11&&m.buffer[1]==0x22&&m.buffer[2]==0x33); }
    DONE();
}

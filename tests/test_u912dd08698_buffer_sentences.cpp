// Unit u912dd08698 — CdrMessageBuffer sentences (40 theorems).
// One check per theorem of CdrMessageBuffer.lean (CDRMessage.h semantics).
#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <vector>
#include <cstring>
using namespace moonds::rtps;
using M = CDRMessage; using C = CDRMessageCreator; using B = std::vector<octet>;
int main() {
    // initCDRMsg_resets: empties buffer, resets pos=length=0, sets max_size=size
    { CDRMessage_t m; m.msg_endian=LITTLEEND; octet x=7; M::addData(&m,&x,1); m.length=42;
      CHECK(M::initCDRMsg(&m,128)); CHECK(m.buffer.empty()&&m.w_pos==0&&m.length==0&&m.max_size==128); }
    // initCDRMsg_keeps_endian: msg_endian is not touched
    { CDRMessage_t m; m.msg_endian=LITTLEEND; M::initCDRMsg(&m,64); CHECK(m.msg_endian==LITTLEEND); }
    // initCDRMsgDefault_capacity: one-arg form uses RTPS_MESSAGE_DEFAULT_SIZE=10000 (current CdrMessage theory)
    { CDRMessage_t m; m.max_size=1; M::initCDRMsg(&m); CHECK(m.max_size==RTPS_MESSAGE_DEFAULT_SIZE&&RTPS_MESSAGE_DEFAULT_SIZE==10000); }
    // fresh_is_big_empty: default CDRMessage_t is BIGEND, empty, pos=0
    { CDRMessage_t m; CHECK(m.msg_endian==BIGEND&&m.buffer.empty()&&m.w_pos==0); }
    // addData_ok_iff: succeeds iff pos+n<=max_size
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet d[5]={1,2,3,4,5};
      CHECK(M::addData(&m,d,4)); CHECK(!M::addData(&m,d,1));
      M::initCDRMsg(&m,4); CHECK(!M::addData(&m,d,5)); }
    // addData_fail_unchanged: on failure message is unchanged
    { CDRMessage_t m; M::initCDRMsg(&m,2); octet d[3]={1,2,3};
      M::addData(&m,d,2); uint16_t p=m.w_pos; size_t s=m.buffer.size();
      CHECK(!M::addData(&m,d,1)); CHECK(m.w_pos==p&&m.buffer.size()==s); }
    // addData_ok_appends: appends bytes and advances pos by n
    { CDRMessage_t m; M::initCDRMsg(&m,10); octet a[3]={0xAA,0xBB,0xCC};
      CHECK(M::addData(&m,a,3)); CHECK(m.w_pos==3&&(m.buffer==B{0xAA,0xBB,0xCC})); }
    // addData_keeps_cap_endian: never changes max_size or msg_endian
    { CDRMessage_t m; M::initCDRMsg(&m,20); m.msg_endian=LITTLEEND;
      uint16_t cap=m.max_size; octet x=1; M::addData(&m,&x,1);
      CHECK(m.max_size==cap&&m.msg_endian==LITTLEEND); }
    // addData_writer_inv: pos==buffer.size() invariant preserved
    { CDRMessage_t m; M::initCDRMsg(&m,20); CHECK(m.w_pos==m.buffer.size());
      octet x=5; M::addData(&m,&x,1); CHECK(m.w_pos==m.buffer.size()); }
    // addData_pos_le_cap: pos never exceeds max_size
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet d[5]={1,2,3,4,5};
      M::addData(&m,d,4); M::addData(&m,d,5); CHECK(m.w_pos<=m.max_size); }
    // addDataReversed_appends: bytes in reverse order
    { CDRMessage_t m; M::initCDRMsg(&m,10); octet d[4]={1,2,3,4};
      CHECK(M::addDataReversed(&m,d,4)); CHECK((m.buffer==B{4,3,2,1})&&m.w_pos==4); }
    // appendMsg_eq_addData: appendMsg(a,b)==addData(a,b.buffer)
    { CDRMessage_t a,b; M::initCDRMsg(&a,20); M::initCDRMsg(&b,10);
      octet d[3]={7,8,9}; M::addData(&b,d,3);
      CHECK(M::appendMsg(&a,&b)); CHECK((a.buffer==B{7,8,9})&&a.w_pos==3); }
    // addOctet_always_true: reports true even on overflow
    { CDRMessage_t m; M::initCDRMsg(&m,0); CHECK(M::addOctet(&m,0xFF)); }
    // addOctet_silent_overflow: nothing written when no room
    { CDRMessage_t m; M::initCDRMsg(&m,0); M::addOctet(&m,0xFF);
      CHECK(m.w_pos==0&&m.buffer.empty()); }
    // encU16_length: uint16 always encodes to 2 bytes
    { CDRMessage_t b,l; M::initCDRMsg(&b,4); M::initCDRMsg(&l,4);
      b.msg_endian=BIGEND; l.msg_endian=LITTLEEND;
      M::addUInt16(&b,0x0A0B); M::addUInt16(&l,0x0A0B);
      CHECK(b.w_pos==2&&l.w_pos==2); }
    // encU32_length: uint32 always encodes to 4 bytes
    { CDRMessage_t m; M::initCDRMsg(&m,8); M::addUInt32(&m,0x01020304u); CHECK(m.w_pos==4); }
    // encU16_little_reverse: little-endian is big-endian reversed
    { CDRMessage_t b,l; M::initCDRMsg(&b,4); M::initCDRMsg(&l,4);
      b.msg_endian=BIGEND; l.msg_endian=LITTLEEND;
      M::addUInt16(&b,0x1234); M::addUInt16(&l,0x1234);
      CHECK((b.buffer==B{0x12,0x34})&&(l.buffer==B{0x34,0x12})); }
    // encU32_little_reverse: little-endian uint32 is big-endian reversed
    { CDRMessage_t b,l; M::initCDRMsg(&b,8); M::initCDRMsg(&l,8);
      b.msg_endian=BIGEND; l.msg_endian=LITTLEEND;
      M::addUInt32(&b,0x01020304u); M::addUInt32(&l,0x01020304u);
      CHECK((b.buffer==B{1,2,3,4})&&(l.buffer==B{4,3,2,1})); }
    // encU32_octets: every encoded byte is a valid octet (0..255)
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=BIGEND;
      M::addUInt32(&m,0xFFFFFFFFu); for (octet o:m.buffer) CHECK(o<=255u); }
    // addUInt16_always_true: always reports success
    { CDRMessage_t m; M::initCDRMsg(&m,0); CHECK(M::addUInt16(&m,0x1234)); }
    // addData_two: two successive one-byte writes both succeed
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet a=0x11,b2=0x22;
      CHECK(M::addData(&m,&a,1)&&M::addData(&m,&b2,1));
      CHECK((m.buffer==B{0x11,0x22})&&m.w_pos==2); }
    // addUInt16_bytes: both paths produce the msg_endian encoding
    { CDRMessage_t b,l; M::initCDRMsg(&b,8); M::initCDRMsg(&l,8);
      b.msg_endian=BIGEND; l.msg_endian=LITTLEEND;
      CHECK(M::addUInt16(&b,0xABCD)&&M::addUInt16(&l,0xABCD));
      CHECK((b.buffer==B{0xAB,0xCD})&&(l.buffer==B{0xCD,0xAB})); }
    // addUInt16_partial_write: swapped path with 1 byte room → only first byte
    { CDRMessage_t m; M::initCDRMsg(&m,1);
      m.msg_endian=(DEFAULT_ENDIAN==BIGEND)?LITTLEEND:BIGEND;
      CHECK(M::addUInt16(&m,0x1234)); CHECK(m.w_pos==1); }
    // addEntityId_ok_iff: strict guard pos+4<max_size
    { EntityId_t id(1,2,3,4);
      CDRMessage_t a; M::initCDRMsg(&a,4); CHECK(!M::addEntityId(&a,&id));
      CDRMessage_t b; M::initCDRMsg(&b,5); CHECK(M::addEntityId(&b,&id)); }
    // addEntityId_stricter_than_addData: rejects what addData accepts at boundary
    { EntityId_t id(0xAA,0xBB,0xCC,0xDD); octet raw[4]={0xAA,0xBB,0xCC,0xDD};
      CDRMessage_t a; M::initCDRMsg(&a,4); CDRMessage_t b2; M::initCDRMsg(&b2,4);
      CHECK(M::addData(&a,raw,4)); CHECK(!M::addEntityId(&b2,&id)); }
    // addEntityId_endian_free: verbatim in both byte orders
    { EntityId_t id(0x11,0x22,0x33,0x44);
      CDRMessage_t b,l; M::initCDRMsg(&b,8); M::initCDRMsg(&l,8);
      b.msg_endian=BIGEND; l.msg_endian=LITTLEEND;
      CHECK(M::addEntityId(&b,&id)&&M::addEntityId(&l,&id));
      CHECK(b.buffer==l.buffer&&(b.buffer==B{0x11,0x22,0x33,0x44})); }
    // encSeqNum_length: sequence number is 8 bytes
    { CDRMessage_t m; M::initCDRMsg(&m,16); SequenceNumber_t sn{0,0};
      CHECK(M::addSequenceNumber(&m,&sn)); CHECK(m.w_pos==8); }
    // encSeqNum_high_first: high word written before low word
    { CDRMessage_t m; M::initCDRMsg(&m,16); SequenceNumber_t sn{1,2};
      M::addSequenceNumber(&m,&sn); CHECK((m.buffer==B{0,0,0,1,0,0,0,2})); }
    // encSNSet_length: base(8)+numBits(4)+bitmap words
    { CDRMessage_t m; M::initCDRMsg(&m,64);
      SequenceNumberSet_t s; s.base={0,1}; s.numBits=32; s.bitmap={0x80000000u};
      CHECK(M::addSequenceNumberSet(&m,&s)); CHECK(m.w_pos==16); }
    // readOctet_none: fails when no byte remains after pos
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet x=7; M::addData(&m,&x,1);
      m.w_pos=1; octet o=0; CHECK(!M::readOctet(&m,&o)&&m.w_pos==1); }
    // readOctet_after_add: returns byte just written, advances by 1
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet w=0xAB; M::addData(&m,&w,1); m.w_pos=0;
      octet r=0; CHECK(M::readOctet(&m,&r)&&r==0xAB&&m.w_pos==1); }
    // readUInt16_none: fails when <2 bytes remain
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet x=1; M::addData(&m,&x,1);
      m.w_pos=0; uint16_t v=0; CHECK(!M::readUInt16(&m,&v)); }
    // readUInt16_roundtrip: round-trips in big-endian
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=BIGEND;
      M::addUInt16(&m,0x5678); m.w_pos=0;
      uint16_t v=0; CHECK(M::readUInt16(&m,&v)&&v==0x5678&&m.w_pos==2); }
    // readUInt16_roundtrip little-endian
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=LITTLEEND;
      M::addUInt16(&m,0x5678); m.w_pos=0;
      uint16_t v=0; CHECK(M::readUInt16(&m,&v)&&v==0x5678&&m.w_pos==2); }
    // readUInt32_roundtrip big-endian
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=BIGEND;
      M::addUInt32(&m,0xDEADBEEFu); m.w_pos=0;
      uint32_t v=0; CHECK(M::readUInt32(&m,&v)&&v==0xDEADBEEFu&&m.w_pos==4); }
    // readUInt32_roundtrip little-endian
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=LITTLEEND;
      M::addUInt32(&m,0xDEADBEEFu); m.w_pos=0;
      uint32_t v=0; CHECK(M::readUInt32(&m,&v)&&v==0xDEADBEEFu&&m.w_pos==4); }
    // fromU32_toU32 / toU32_lt: int32 bit pattern round-trips
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=BIGEND;
      M::addInt32(&m,-1); m.w_pos=0;
      int32_t v=0; CHECK(M::readInt32(&m,&v)&&v==-1);
      M::initCDRMsg(&m,8); M::addInt32(&m,-2147483647-1); m.w_pos=0;
      CHECK(M::readInt32(&m,&v)&&v==-2147483647-1); }
    // readInt32_roundtrip little-endian
    { CDRMessage_t m; M::initCDRMsg(&m,8); m.msg_endian=LITTLEEND;
      M::addInt32(&m,42); m.w_pos=0; int32_t v=0; CHECK(M::readInt32(&m,&v)&&v==42); }
    // readData_none: fails when <len bytes remain
    { CDRMessage_t m; M::initCDRMsg(&m,4); octet x=1; M::addData(&m,&x,1);
      m.w_pos=0; octet buf[2]; CHECK(!M::readData(&m,buf,2)); CHECK(m.w_pos==0); }
    // readData_roundtrip: returns exactly the bytes written
    { CDRMessage_t m; M::initCDRMsg(&m,10); octet src[4]={0x11,0x22,0x33,0x44};
      M::addData(&m,src,4); m.w_pos=0;
      octet dst[4]={}; CHECK(M::readData(&m,dst,4)&&m.w_pos==4);
      CHECK(std::memcmp(src,dst,4)==0); }
    // readDataReversed_roundtrip: undoes addDataReversed
    { CDRMessage_t m; M::initCDRMsg(&m,10); octet orig[4]={0xAA,0xBB,0xCC,0xDD};
      M::addDataReversed(&m,orig,4); m.w_pos=0;
      octet got[4]={}; CHECK(M::readDataReversed(&m,got,4));
      CHECK(std::memcmp(orig,got,4)==0); }
    DONE();
}

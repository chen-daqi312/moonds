// Unit u79c2973e99: one check per CdrMessageReader theorem (23 theorems).
// dec32_rev, readData, readDataReversed, readOctet, readInt16, readInt32, readUInt32,
// readEntityId, readSequenceNumber, readParameterList, extractHeader.
#include <cstring>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
};
}}
using B = std::vector<octet>;

static CDRMessage_t rm(const B& b, Endianness_t e, uint16_t pos = 0) {
    CDRMessage_t m;
    m.buffer = b;
    m.max_size = static_cast<uint16_t>(b.size());
    m.w_pos = pos;
    m.msg_endian = e;
    return m;
}

int main() {
    MessageReceiver r;
    B b{1, 2, 3, 4, 5, 6, 7, 8, 9, 10};

    // ── dec32_rev: decoding reversed bytes in one endianness equals decoding in the other ─
    // big[d,c,b,a] == little[a,b,c,d]; little[d,c,b,a] == big[a,b,c,d]
    { CDRMessage_t be = rm(B{4,3,2,1,0}, BIGEND), le = rm(B{1,2,3,4,0}, LITTLEEND);
      int32_t vbe, vle; r.readInt32(&be, &vbe); r.readInt32(&le, &vle);
      CHECK(vbe == vle);
      CDRMessage_t be2 = rm(B{1,2,3,4,0}, BIGEND), le2 = rm(B{4,3,2,1,0}, LITTLEEND);
      r.readInt32(&be2, &vbe); r.readInt32(&le2, &vle);
      CHECK(vbe == vle); }

    // ── readData_length: readData always yields exactly n octets ──────────────────────────
    { CDRMessage_t m = rm(b, BIGEND); octet o[10]; r.readData(&m, o, 10); CHECK(m.w_pos == 0); }

    // ── readData_four: readData copies the 4 octets starting at pos in order ───────────────
    { CDRMessage_t m = rm(b, BIGEND, 2); octet o[4]; r.readData(&m, o, 4);
      CHECK(o[0]==3 && o[1]==4 && o[2]==5 && o[3]==6 && m.w_pos==2); }

    // ── readDataReversed_four: reversed copy of the 4 octets starting at pos ──────────────
    { CDRMessage_t m = rm(b, BIGEND, 1); octet o[4]; r.readDataReversed(&m, o, 4);
      CHECK(o[0]==5 && o[1]==4 && o[2]==3 && o[3]==2 && m.w_pos==1); }

    // ── readData_unbounded: readData does not depend on max_size (no bound check) ──────────
    { CDRMessage_t m = rm(b, BIGEND, 8); m.max_size = 0; octet o[4];
      CHECK(r.readData(&m, o, 4) && o[0]==9 && o[1]==10 && o[2]==0 && o[3]==0 && m.w_pos==8); }

    // ── readOctet_spec: readOctet reads the octet at pos and advances by one ───────────────
    { CDRMessage_t m = rm(b, BIGEND, 3); octet o; CHECK(r.readOctet(&m, &o) && o==4 && m.w_pos==4); }

    // ── readOctet_last: the last octet of a message (pos+1==max_size) is never readable ───
    { CDRMessage_t m = rm(B{0x42}, BIGEND); m.max_size = 1; octet o=0;
      CHECK(!r.readOctet(&m, &o) && m.w_pos==0); }

    // ── readEntityId_spec: four octets copied verbatim, independent of endianness ──────────
    { for (Endianness_t e : {BIGEND, LITTLEEND}) {
        CDRMessage_t m = rm(b, e); EntityId_t id;
        CHECK(r.readEntityId(&m, &id) && id.value[0]==1 && id.value[3]==4 && m.w_pos==4); } }

    // ── readInt32_spec: value decoded in the message's byte order ─────────────────────────
    { CDRMessage_t be = rm(b, BIGEND); int32_t v; CHECK(r.readInt32(&be, &v) && v==0x01020304 && be.w_pos==4); }
    { CDRMessage_t le = rm(b, LITTLEEND); int32_t v; CHECK(r.readInt32(&le, &v) && v==0x04030201 && le.w_pos==4); }

    // ── readInt32_fail: a bounded read fails when pos+4 >= max_size ──────────────────────
    { CDRMessage_t m = rm(B{1,2,3,4}, BIGEND); int32_t v=7;
      CHECK(!r.readInt32(&m, &v) && v==7 && m.w_pos==0); }

    // ── readInt32_tail: exactly 4 octets remaining (pos+4==max_size) cannot be read ───────
    { B buf(8, 0); CDRMessage_t m = rm(buf, BIGEND, 4); m.max_size=8; int32_t v;
      CHECK(!r.readInt32(&m, &v) && m.w_pos==4); }

    // ── readUInt32_eq: readUInt32 and readInt32 read the same bit pattern ────────────────
    { CDRMessage_t a = rm(B{0xFF,0xFF,0xFF,0xFF,0}, BIGEND);
      CDRMessage_t b2 = a; int32_t i; uint32_t u;
      r.readInt32(&a, &i); r.readUInt32(&b2, &u);
      CHECK(i == -1 && u == 0xFFFFFFFFu); }

    // ── readInt16_spec: value decoded in the message's byte order; advance 2 ────────────
    { CDRMessage_t be = rm(b, BIGEND); int16_t v; CHECK(r.readInt16(&be, &v) && v==0x0102 && be.w_pos==2); }
    { CDRMessage_t le = rm(b, LITTLEEND); int16_t v; CHECK(r.readInt16(&le, &v) && v==0x0201 && le.w_pos==2); }

    // ── readSequenceNumber_spec: high (int32) then low (uint32) in message order; advance 8 ─
    { CDRMessage_t m = rm(b, BIGEND); SequenceNumber_t sn;
      CHECK(r.readSequenceNumber(&m, &sn) && sn.high==0x01020304 && sn.low==0x05060708u && m.w_pos==8); }
    { CDRMessage_t m = rm(b, LITTLEEND); SequenceNumber_t sn;
      CHECK(r.readSequenceNumber(&m, &sn) && sn.high==0x04030201 && sn.low==0x08070605u && m.w_pos==8); }

    // ── readSequenceNumber_fail: fails when pos+8 >= max_size ────────────────────────────
    { CDRMessage_t m = rm(B(8, 0), BIGEND); SequenceNumber_t sn;
      CHECK(!r.readSequenceNumber(&m, &sn) && m.w_pos==0); }

    // ── paramList_sentinel: a sentinel id ends the list and skips its 2-octet length ──────
    { B p{0x00,0x01, 0x00,0x00, 0xEE}; CDRMessage_t m = rm(p, BIGEND);
      std::vector<Parameter_t> l;
      CHECK(r.readParameterList(&m, &l) && l.empty() && m.w_pos==4); }

    // ── paramList_step: a non-sentinel reads length, records value, skips value ──────────
    { B p{0x00,0x15, 0x00,0x02, 0xAA,0xBB, 0x00,0x01, 0x00,0x00, 0xEE};
      CDRMessage_t m = rm(p, BIGEND); std::vector<Parameter_t> l;
      CHECK(r.readParameterList(&m, &l) && l.size()==1 && l[0].pid==0x15 && l[0].value==B({0xAA,0xBB})); }

    // ── param_value_length: each recorded parameter value has exactly the announced length ─
    { B p{0x00,0x70, 0x00,0x00, 0x00,0x01, 0x00,0x00, 0xEE};
      CDRMessage_t m = rm(p, BIGEND); std::vector<Parameter_t> l;
      r.readParameterList(&m, &l);
      CHECK(l.size()==1 && l[0].value.size()==0 && l[0].pid==0x70); }

    // ── paramList_fail: a failed id read aborts the list (returns false) ─────────────────
    { CDRMessage_t m = rm(B{0x00,0x15, 0x00}, BIGEND); std::vector<Parameter_t> l;
      CHECK(!r.readParameterList(&m, &l)); }

    // ── paramList_prefix: parameters are kept in reading order ───────────────────────────
    { B p{0x00,0x15, 0x00,0x02, 0xAA,0xBB,
          0x00,0x70, 0x00,0x00,
          0x00,0x01, 0x00,0x00, 0xEE};
      CDRMessage_t m = rm(p, BIGEND); std::vector<Parameter_t> l;
      r.readParameterList(&m, &l);
      CHECK(l.size()==2 && l[0].pid==0x15 && l[1].pid==0x70); }

    // ── extractHeader_iff: succeeds exactly when absolute bytes 0-3 are 'R','T','P','S' ───
    { B h{'R','T','P','S', 2,1, 1,15, 7,7,7,7,7,7,7,7,7,7,7,7};
      CDRMessage_t m = rm(h, BIGEND, 12); Header_t H; H.guidPrefix.value[0]=0x55;
      CHECK(MessageReceiverTestAccess::extract(r, &m, &H) && m.w_pos==12);
      // The header fields are NOT filled in (H stays as before)
      CHECK(H.guidPrefix.value[0]==0x55 && H.guidPrefix.value[1]==0);
      // Any byte differs → false
      for (int i=0;i<4;++i) { B bad=h; bad[i]='X'; CDRMessage_t mb=rm(bad,BIGEND);
        CHECK(!MessageReceiverTestAccess::extract(r,&mb,&H)); } }

    // ── extractHeader_pos: the read position is irrelevant to extractHeader ───────────────
    { B h{'R','T','P','S',0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};
      CDRMessage_t m0=rm(h,BIGEND,0), m5=rm(h,BIGEND,5); Header_t H;
      bool r0=MessageReceiverTestAccess::extract(r,&m0,&H);
      bool r5=MessageReceiverTestAccess::extract(r,&m5,&H);
      CHECK(r0==r5 && r0==true); }

    // ── extractHeader_magic: a message beginning with "RTPS" passes, whatever follows ─────
    { B h{'R','T','P','S',0xFF,0xFF,0xFF}; CDRMessage_t m=rm(h,BIGEND); Header_t H;
      CHECK(MessageReceiverTestAccess::extract(r,&m,&H)); }

    DONE();
}


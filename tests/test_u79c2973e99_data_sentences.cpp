// Unit u79c2973e99: one check per DataSubmessageSerialization theorem (60 theorems).
// u16_length, paramsBytes_length, endian_flag_set/clear, body_starts, extra_flags_zero,
// ids_at_offset_4, fixedPart_length, no_qos_when_flag_clear, qos_when_flag_set,
// qos_ends_with_sentinel, no_payload, payload_default_endian, payload_reversed,
// payloadPart_length, dataBody_length, dataBody_minimal, body_ignores_writerSN,
// body_ignores_bool_fields, createSubmessageData_layout/prefix/ok,
// createMessageData_layout/ok.  The 36 sentence_* theorems re-state the same properties.
#include <cstdint>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

// Extract body bytes (bytes after the 4-byte submessage header).
static B body(const CDRMessage_t& m) { return B(m.buffer.begin()+4, m.buffer.end()); }

// Decode a 16-bit value in the given byte order from offset i.
static uint16_t u16(const B& b, size_t i, bool big) {
    return big ? uint16_t(uint16_t(b[i])<<8 | b[i+1])
               : uint16_t(uint16_t(b[i+1])<<8 | b[i]);
}

// Build a sample DATA submessage record.
static SubmsgData_t sample(bool big, bool qos, bool data, bool key) {
    SubmsgData_t d;
    d.SubmessageHeader.flags[0]=big;
    d.SubmessageHeader.flags[1]=qos;
    d.SubmessageHeader.flags[2]=data;
    d.SubmessageHeader.flags[3]=key;
    d.readerId  = EntityId_t(1, 2, 3, 4);
    d.writerId  = EntityId_t(5, 6, 7, 8);
    d.inlineQos = {Parameter_t{0x0070, {9, 9, 9, 9}}};
    d.serializedPayload = {0x0A, 0x0B, 0x0C};
    return d;
}

int main() {
    // ── u16_length: a 16-bit field is two bytes in either byte order ──────────────────────
    { CDRMessage_t be, le; le.msg_endian=LITTLEEND;
      C::addUshort(&be, 0xABCD); C::addUshort(&le, 0xABCD);
      CHECK(be.w_pos==2 && le.w_pos==2); }

    // ── paramsBytes_length: each parameter takes 4 + value.length bytes ──────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,true,false,false);
      C::createSubmessageData(&m,&d);
      B b=body(m);
      // params: 0x0070, len=4, value={9,9,9,9} → 2+2+4=8 bytes; then sentinel (2+2=4)
      // fixed = 12; total body = 12 + 8 + 4 = 24
      CHECK(b.size()==24); }

    // ── endian_flag_set: flag 0 set → body byte order is BIGEND ──────────────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false);
      C::createSubmessageData(&m,&d);
      B b=body(m);
      // extra flags (zero ushort) in BIGEND = {0,0}; otq=16 = {0,16}
      CHECK(b[0]==0 && b[1]==0 && b[2]==0 && b[3]==16); }

    // ── endian_flag_clear: flag 0 clear → body byte order is LITTLEEND ───────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false);
      C::createSubmessageData(&m,&d);
      B b=body(m);
      // extra flags zero in LITTLEEND = {0,0}; otq=16 in LITTLEEND = {16,0}
      CHECK(b[0]==0 && b[1]==0 && b[2]==16 && b[3]==0); }

    // ── body_starts: body starts with zero extra flags and octetsToInlineQos ─────────────
    { for (int big=0;big<2;++big) {
        CDRMessage_t m; SubmsgData_t d=sample(big,false,false,false);
        C::createSubmessageData(&m,&d); B b=body(m);
        CHECK(u16(b,0,big)==0);
        CHECK(u16(b,2,big)==RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG); } }

    // ── extra_flags_zero: the extra flags field is zero in either byte order ───────────────
    { CDRMessage_t be, le; SubmsgData_t db=sample(true,false,false,false), dl=sample(false,false,false,false);
      C::createSubmessageData(&be,&db); C::createSubmessageData(&le,&dl);
      CHECK(body(be)[0]==0 && body(be)[1]==0);
      CHECK(body(le)[0]==0 && body(le)[1]==0); }

    // ── ids_at_offset_4: readerId at bytes 4-7, writerId at bytes 8-11 of the body ───────
    { for (int big=0;big<2;++big) {
        CDRMessage_t m; SubmsgData_t d=sample(big,false,false,false);
        C::createSubmessageData(&m,&d); B b=body(m);
        CHECK(B(b.begin()+4,b.begin()+8)==B({1,2,3,4}));
        CHECK(B(b.begin()+8,b.begin()+12)==B({5,6,7,8})); } }

    // ── fixedPart_length: the fixed part (before inline QoS) is 12 bytes ─────────────────
    { for (int big=0;big<2;++big) {
        CDRMessage_t m; SubmsgData_t d=sample(big,false,false,false);
        C::createSubmessageData(&m,&d);
        CHECK(body(m).size()==12); } }

    // ── no_qos_when_flag_clear: flag 1 clear → no QoS bytes ──────────────────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false);
      C::createSubmessageData(&m,&d); CHECK(body(m).size()==12); }

    // ── qos_when_flag_set: flag 1 set → every parameter written in order ─────────────────
    { for (int big=0;big<2;++big) {
        CDRMessage_t m; SubmsgData_t d=sample(big,true,false,false);
        C::createSubmessageData(&m,&d); B b=body(m);
        // param 0x0070, len=4, value={9,9,9,9}: at offset 12
        CHECK(u16(b,12,big)==0x0070); } }

    // ── qos_ends_with_sentinel: QoS closes with PID_SENTINEL (0x0001) and zero ushort ────
    { for (int big=0;big<2;++big) {
        CDRMessage_t m; SubmsgData_t d=sample(big,true,false,false);
        C::createSubmessageData(&m,&d); B b=body(m);
        // body = 12 fixed + 8 param + 4 sentinel = 24 bytes
        // sentinel at offset 20 (big: {0,1}; little: {1,0})
        CHECK(u16(b,20,big)==PID_SENTINEL);
        CHECK(u16(b,22,big)==0); } }

    // ── no_payload: neither flag 2 nor flag 3 set → no payload ───────────────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false);
      C::createSubmessageData(&m,&d); CHECK(body(m).size()==12); }

    // ── payload_default_endian: flag 2|3 set + body == DEFAULT_ENDIAN → payload as is ────
    { const bool big = (DEFAULT_ENDIAN==BIGEND);
      CDRMessage_t m; SubmsgData_t d=sample(big,false,true,false);
      C::createSubmessageData(&m,&d); B b=body(m);
      B tail(b.begin()+12,b.end());
      CHECK(tail==B({0x0A,0x0B,0x0C})); }

    // ── payload_reversed: flag 2|3 set + body != DEFAULT_ENDIAN → payload reversed ───────
    { const bool big = (DEFAULT_ENDIAN!=BIGEND);  // body endian opposite to default
      CDRMessage_t m; SubmsgData_t d=sample(big,false,true,false);
      C::createSubmessageData(&m,&d); B b=body(m);
      B tail(b.begin()+12,b.end());
      CHECK(tail==B({0x0C,0x0B,0x0A})); }

    // ── payloadPart_length: payload section has the payload's length when present ──────────
    { for (int big=0;big<2;++big) {
        CDRMessage_t with_data, without; SubmsgData_t dw=sample(big,false,true,false), dn=sample(big,false,false,false);
        C::createSubmessageData(&with_data,&dw); C::createSubmessageData(&without,&dn);
        CHECK(body(with_data).size()==12+3);
        CHECK(body(without).size()==12); } }

    // ── dataBody_length: 12 + (flag1? params+4:0) + (flag2|3? payload:0) ────────────────
    { for (int big=0;big<2;++big) {
        // minimal (no flags beyond byte order)
        { CDRMessage_t m; SubmsgData_t d=sample(big,false,false,false); C::createSubmessageData(&m,&d); CHECK(body(m).size()==12); }
        // flag1 only
        { CDRMessage_t m; SubmsgData_t d=sample(big,true,false,false); C::createSubmessageData(&m,&d); CHECK(body(m).size()==12+8+4); }
        // flag2 only
        { CDRMessage_t m; SubmsgData_t d=sample(big,false,true,false); C::createSubmessageData(&m,&d); CHECK(body(m).size()==12+3); }
        // flag3 only
        { CDRMessage_t m; SubmsgData_t d=sample(big,false,false,true); C::createSubmessageData(&m,&d); CHECK(body(m).size()==12+3); }
        // flag1+flag2
        { CDRMessage_t m; SubmsgData_t d=sample(big,true,true,false); C::createSubmessageData(&m,&d); CHECK(body(m).size()==12+8+4+3); } } }

    // ── dataBody_minimal: no flags beyond byte order → body is exactly 12 bytes ──────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(body(m).size()==12); }

    // ── body_ignores_writerSN: body does not depend on writerSN ──────────────────────────
    { CDRMessage_t a,c; SubmsgData_t x=sample(true,true,true,false), y=x;
      y.writerSN.high=77; y.writerSN.low=9;
      C::createSubmessageData(&a,&x); C::createSubmessageData(&c,&y);
      CHECK(a.buffer==c.buffer); }

    // ── body_ignores_bool_fields: only header flags decide the layout ─────────────────────
    { CDRMessage_t a,c; SubmsgData_t x=sample(true,true,true,false), y=x;
      y.endiannessFlag=!y.endiannessFlag; y.inlineQosFlag=!y.inlineQosFlag;
      y.dataFlag=!y.dataFlag; y.keyFlag=!y.keyFlag;
      C::createSubmessageData(&a,&x); C::createSubmessageData(&c,&y);
      CHECK(a.buffer==c.buffer); }

    // ── createSubmessageData_layout: subhdr with body length, then body, appended ─────────
    { CDRMessage_t m; C::addOctet(&m,0x42); SubmsgData_t d=sample(true,false,true,false);
      C::createSubmessageData(&m,&d);
      CHECK(m.buffer[0]==0x42 && m.buffer[1]==DATA); }

    // ── createSubmessageData_prefix: existing bytes are kept as a prefix ──────────────────
    { CDRMessage_t m; C::addOctet(&m,0x42); SubmsgData_t d=sample(true,false,false,false);
      C::createSubmessageData(&m,&d);
      CHECK(m.buffer[0]==0x42); }

    // ── createSubmessageData_ok: returns true ────────────────────────────────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false);
      CHECK(C::createSubmessageData(&m,&d)); }

    // ── createMessageData_layout: RTPS header + DATA submessage ──────────────────────────
    { GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=octet(0x10+i);
      CDRMessage_t full,sub; SubmsgData_t d=sample(false,true,true,false);
      C::createMessageData(&full,gp,&d); C::createSubmessageData(&sub,&d);
      CHECK(full.w_pos==20+sub.w_pos);
      CHECK(full.buffer[0]=='R' && full.buffer[1]=='T' && full.buffer[2]=='P' && full.buffer[3]=='S');
      CHECK(full.buffer[4]==PROTOCOLVERSION.major && full.buffer[5]==PROTOCOLVERSION.minor);
      CHECK(full.buffer[6]==0 && full.buffer[7]==0);
      CHECK(full.buffer[8]==0x10 && full.buffer[19]==0x1B);
      CHECK(B(full.buffer.begin()+20,full.buffer.end())==sub.buffer); }

    // ── createMessageData_ok: returns true ───────────────────────────────────────────────
    { CDRMessage_t m; GuidPrefix_t gp; SubmsgData_t d=sample(true,false,false,false);
      CHECK(C::createMessageData(&m,gp,&d)); }

    // ── sentence_summary_1 (re-states body_starts, ids_at_offset_4, qos_ends_with_sentinel,
    //    payloadPart_length, createSubmessageData_layout) ─────────────────────────────────
    { CDRMessage_t m; SubmsgData_t d=sample(true,true,true,false); C::createSubmessageData(&m,&d);
      B b=body(m);
      CHECK(u16(b,0,true)==0);  // body_starts: extra flags=0
      CHECK(B(b.begin()+4,b.begin()+12)==B({1,2,3,4,5,6,7,8}));  // ids_at_offset_4
      CHECK(u16(b,20,true)==PID_SENTINEL);  // qos_ends_with_sentinel
      CHECK(B(b.begin()+24,b.end()).size()==3);  // payloadPart_length
      CHECK(m.buffer[0]==DATA); }  // createSubmessageData_layout

    // ── sentence_summary_2 (re-states createMessageData_layout) ──────────────────────────
    { CDRMessage_t m; GuidPrefix_t gp; SubmsgData_t d=sample(false,false,false,false);
      C::createMessageData(&m,gp,&d); CHECK(m.buffer[0]=='R' && m.buffer[1]=='T'); }

    // ── sentence_semantics_1..18 (all already exercised above; re-verify key ones) ────────
    // endian_flag_set
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false); C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(u16(b,2,true)==RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG); }
    // endian_flag_clear
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(u16(b,2,false)==RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG); }
    // body_starts (zero extra flags)
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(b[0]==0 && b[1]==0); }
    // ids_at_offset_4 (little-endian body)
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(B(b.begin()+4,b.begin()+8)==B({1,2,3,4})); }
    // fixedPart_length
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(body(m).size()==12); }
    // no_qos_when_flag_clear
    { CDRMessage_t with_qos,without_qos; SubmsgData_t dq=sample(true,true,false,false), dn=sample(true,false,false,false);
      C::createSubmessageData(&with_qos,&dq); C::createSubmessageData(&without_qos,&dn);
      CHECK(body(without_qos).size()==12 && body(with_qos).size()>12); }
    // qos_when_flag_set (parameter at offset 12)
    { CDRMessage_t m; SubmsgData_t d=sample(false,true,false,false); C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(u16(b,12,false)==0x0070); }
    // qos_ends_with_sentinel (little-endian: sentinel bytes {0x01,0x00})
    { CDRMessage_t m; SubmsgData_t d=sample(false,true,false,false); C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(u16(b,20,false)==PID_SENTINEL); }
    // no_payload (flag2=false, flag3=false)
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(body(m).size()==12); }
    // payload_default_endian
    { const bool big=(DEFAULT_ENDIAN==BIGEND); CDRMessage_t m; SubmsgData_t d=sample(big,false,false,true);
      C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(B(b.begin()+12,b.end())==B({0x0A,0x0B,0x0C})); }
    // payload_reversed
    { const bool big=(DEFAULT_ENDIAN!=BIGEND); CDRMessage_t m; SubmsgData_t d=sample(big,false,true,false);
      C::createSubmessageData(&m,&d); B b=body(m);
      CHECK(B(b.begin()+12,b.end())==B({0x0C,0x0B,0x0A})); }
    // payloadPart_length (key flag)
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,true); C::createSubmessageData(&m,&d);
      CHECK(body(m).size()==12+3); }
    // dataBody_length
    { CDRMessage_t m; SubmsgData_t d=sample(true,true,false,false); C::createSubmessageData(&m,&d);
      CHECK(body(m).size()==12+8+4); }
    // dataBody_minimal
    { CDRMessage_t m; SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(body(m).size()==12); }
    // body_ignores_writerSN (already above; re-check with key flag)
    { CDRMessage_t a,c; SubmsgData_t x=sample(false,false,false,true), y=x; y.writerSN.high=99;
      C::createSubmessageData(&a,&x); C::createSubmessageData(&c,&y); CHECK(a.buffer==c.buffer); }
    // body_ignores_bool_fields (key flag variant)
    { CDRMessage_t a,c; SubmsgData_t x=sample(false,false,false,true), y=x;
      y.endiannessFlag=true; y.keyFlag=false; y.dataFlag=true;
      C::createSubmessageData(&a,&x); C::createSubmessageData(&c,&y); CHECK(a.buffer==c.buffer); }
    // createSubmessageData_layout (the subhdr length field equals the body size)
    { CDRMessage_t m; SubmsgData_t d=sample(true,false,false,false); C::createSubmessageData(&m,&d);
      uint16_t len=uint16_t(uint16_t(m.buffer[2])<<8|m.buffer[3]);
      CHECK(len==12); }
    // createSubmessageData_prefix (larger existing prefix)
    { CDRMessage_t m; for(int i=0;i<5;++i) C::addOctet(&m,octet(i+1));
      SubmsgData_t d=sample(false,false,false,false); C::createSubmessageData(&m,&d);
      CHECK(m.buffer[0]==1 && m.buffer[4]==5); }
    // createSubmessageData_ok
    { CDRMessage_t m; SubmsgData_t d=sample(false,true,true,false); CHECK(C::createSubmessageData(&m,&d)); }
    // createMessageData_layout (second variant)
    { CDRMessage_t m; GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=octet(i);
      SubmsgData_t d=sample(true,false,false,false); CHECK(C::createMessageData(&m,gp,&d));
      CHECK(m.w_pos==20+16); }  // 20 (hdr) + 4 (subhdr) + 12 (body)
    // createMessageData_ok
    { CDRMessage_t m; GuidPrefix_t gp; SubmsgData_t d=sample(false,false,false,false);
      CHECK(C::createMessageData(&m,gp,&d)); }

    DONE();
}


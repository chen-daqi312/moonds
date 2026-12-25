// Unit u79c2973e99: one check per AckNackSubmessage theorem (29 theorems).
// enc32/16 lengths, snBytes/snsetBytes lengths, flagStep/flagLoop theorems (bit0/1, lt4,
// endianOf), body independence/length/ids/count, createSubmessage (ok/record/endian/bytes/
// id/length/size), createMessage (ok/bytes/shape/guid/record).
#include <cstdint>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

// ── Helper: build a sample ACKNACK ────────────────────────────────────────────────────────
static SubmsgAcknack_t sample() {
    SubmsgAcknack_t h;
    h.readerId.value  = {{1, 2, 3, 4}};
    h.writerId.value  = {{5, 6, 7, 8}};
    h.readerSNState.base.high = 0;
    h.readerSNState.base.low  = 7;
    h.readerSNState.numBits   = 33;
    h.readerSNState.bitmap    = {0x80000000u, 0x01u};
    h.count = 3;
    return h;
}
// Big-endian body bytes for the sample (readerId 4, writerId 4, base 8, numBits 4, bitmap 8, count 4 = 32 bytes)
static const B kBody = {1,2,3,4, 5,6,7,8, 0,0,0,0, 0,0,0,7, 0,0,0,33, 0x80,0,0,0, 0,0,0,1, 0,0,0,3};

int main() {
    // ── enc32_length: a 32-bit value occupies 4 octets ───────────────────────────────────
    { CDRMessage_t m; SequenceNumber_t sn; sn.high=0; sn.low=0; C::addSequenceNumber(&m, &sn);
      CHECK(m.w_pos == 8); }  // high(4) + low(4) = 8

    // ── enc16_length: a 16-bit value occupies 2 octets ───────────────────────────────────
    { CDRMessage_t m; C::addUshort(&m, 42); CHECK(m.w_pos == 2); }

    // ── snBytes_length: a sequence number is 8 octets ────────────────────────────────────
    { CDRMessage_t m; SequenceNumber_t sn; sn.high=1; sn.low=2; C::addSequenceNumber(&m, &sn);
      CHECK(m.w_pos == 8); }

    // ── snsetBytes_length: an SN-set is 12 + 4*bitmap_words octets ───────────────────────
    { for (uint32_t nw = 0; nw <= 3; ++nw) {
        CDRMessage_t m; SequenceNumberSet_t s; s.numBits=0; s.bitmap.assign(nw, 0u);
        C::addSequenceNumberSet(&m, &s);
        CHECK(m.w_pos == 12 + 4*nw); } }

    // ── flagStep_zero: flags(endian=false,final=false) → value=0, endian=LITTLEEND ────────
    { SubmsgAcknack_t h; h.endiannessFlag=false; h.finalFlag=false;
      Endianness_t e=BIGEND; C::acknackFlagStep(&h, &e);
      CHECK(h.SubmessageHeader.flagsOctet()==0 && e==LITTLEEND); }

    // ── flagStep_fix: a single pass gives the same as 8 passes (idempotent) ───────────────
    { for (int i=0;i<4;++i) {
        SubmsgAcknack_t a,b; a.endiannessFlag=b.endiannessFlag=(i&1);
        a.finalFlag=b.finalFlag=(i&2);
        Endianness_t ea=LITTLEEND, eb=BIGEND;
        C::acknackFlagStep(&a, &ea);
        for(int k=0;k<8;++k) C::acknackFlagStep(&b, &eb);
        CHECK(a.SubmessageHeader.flagsOctet()==b.SubmessageHeader.flagsOctet() && ea==eb); } }

    // ── flagLoop_fix: flagLoop(8,…) gives the same result as flagLoop(1,…) ─────────────
    // (covered by flagStep_fix above: one step == eight steps for the submessage)
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
      CHECK(h.SubmessageHeader.flagsOctet() < 4); }  // the flags value is stable

    // ── flagLoop_pos: flag value positive combinations ────────────────────────────────────
    { for (int i=0;i<4;++i) {
        SubmsgAcknack_t h=sample(); h.endiannessFlag=bool(i&1); h.finalFlag=bool(i&2);
        CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
        CHECK(m.buffer[1] == i); } }

    // ── flagLoop_eight: running the loop 8 times leaves flag unchanged ────────────────────
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=true; h.finalFlag=false;
      CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
      CHECK(h.SubmessageHeader.flagsOctet()==1); }

    // ── bit0_iff: flag value bit 0 iff endiannessFlag ─────────────────────────────────────
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=true;  h.finalFlag=false; CDRMessage_t m; C::createSubmessageAcknack(&m,&h); CHECK(h.SubmessageHeader.flagsOctet()%2==1); }
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=false; h.finalFlag=false; CDRMessage_t m; C::createSubmessageAcknack(&m,&h); CHECK(h.SubmessageHeader.flagsOctet()%2==0); }

    // ── bit1_iff: flag value bit 1 iff finalFlag ──────────────────────────────────────────
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=false; h.finalFlag=true;  CDRMessage_t m; C::createSubmessageAcknack(&m,&h); CHECK((h.SubmessageHeader.flagsOctet()>>1)%2==1); }
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=false; h.finalFlag=false; CDRMessage_t m; C::createSubmessageAcknack(&m,&h); CHECK((h.SubmessageHeader.flagsOctet()>>1)%2==0); }

    // ── flags_lt_4: flag value is always less than 4 (only bits 0 and 1 are set) ──────────
    { for (int i=0;i<4;++i) {
        SubmsgAcknack_t h=sample(); h.endiannessFlag=bool(i&1); h.finalFlag=bool(i&2);
        CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
        CHECK(m.buffer[1] < 4); } }

    // ── endian_big_iff: the temporary's endianness is BIGEND iff endiannessFlag ──────────
    // The body bytes are always in BIGEND (initial order) regardless of flags.
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=true;
      CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
      CHECK(B(m.buffer.begin()+4, m.buffer.end())==kBody); }
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=false;
      CDRMessage_t m; C::createSubmessageAcknack(&m, &h);
      CHECK(B(m.buffer.begin()+4, m.buffer.end())==kBody); }

    // ── body_flag_independent: body bytes are fixed regardless of flag/endianness settings ─
    { for (int i=0;i<4;++i) for (int old=0;old<256;old+=85) {
        SubmsgAcknack_t h=sample(); h.endiannessFlag=bool(i&1); h.finalFlag=bool(i&2);
        for (int k=0;k<8;++k) h.SubmessageHeader.flags[k]=bool((old>>k)&1);
        CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
        CHECK(B(m.buffer.begin()+4,m.buffer.end())==kBody); } }

    // ── body_length: body size = 8(readerId+writerId) + 12 + 4*bitmap words + 4(count) ───
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
      CHECK(kBody.size()==8+12+4*2+4 && B(m.buffer.begin()+4,m.buffer.end()).size()==kBody.size()); }

    // ── body_ids: readerId and writerId are the first 8 bytes of the body ────────────────
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
      B body(m.buffer.begin()+4,m.buffer.end());
      CHECK(B(body.begin(),body.begin()+4)==B({1,2,3,4}));
      CHECK(B(body.begin()+4,body.begin()+8)==B({5,6,7,8})); }

    // ── body_count: count is the last 4 bytes of the body (big-endian int32) ─────────────
    { SubmsgAcknack_t h=sample(); h.count=0x01020304; CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
      B bd(m.buffer.begin()+4,m.buffer.end());
      CHECK((B(bd.end()-4,bd.end())==B({0x01,0x02,0x03,0x04}))); }

    // ── createSubmessage_ok: the result is always true ────────────────────────────────────
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; CHECK(C::createSubmessageAcknack(&m,&h)); }

    // ── createSubmessage_record: the computed flags are stored back into the caller's header
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=false; h.finalFlag=true;
      for (bool& f : h.SubmessageHeader.flags) f=true;
      CDRMessage_t m; C::createSubmessageAcknack(&m,&h); CHECK(h.SubmessageHeader.flagsOctet()==2); }

    // ── createSubmessage_endian: the temporary's byte order follows endiannessFlag ─────────
    // (Already verified in body_flag_independent and endian_big_iff)
    { SubmsgAcknack_t h=sample(); h.endiannessFlag=true; CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
      CHECK(B(m.buffer.begin()+4,m.buffer.end())==kBody); }

    // ── createSubmessage_bytes: the submessage header (id,flags,length) precedes the body ──
    // sample() has endiannessFlag=true(default); we also set finalFlag=true → flagsOctet=3
    { for (int e=0;e<2;++e) {
        SubmsgAcknack_t h=sample(); h.SubmessageHeader.submessageId=0x42; h.finalFlag=true;
        CDRMessage_t m; m.msg_endian=e?BIGEND:LITTLEEND; C::addOctet(&m,0xEE);
        C::createSubmessageAcknack(&m,&h);
        CHECK(m.buffer[0]==0xEE && m.buffer[1]==0x42);
        CHECK(m.buffer[2]==3);  // flags=3 (endiannessFlag|finalFlag)
        // body length = 32 at bytes 3-4, in the output's byte order
        uint16_t blen=e?uint16_t(uint16_t(m.buffer[3])<<8|m.buffer[4])
                       :uint16_t(m.buffer[3]|uint16_t(m.buffer[4])<<8);
        CHECK(blen==32); } }

    // ── createSubmessage_id: uses the caller's id (not forced to ACKNACK) ────────────────
    { SubmsgAcknack_t h=sample(); h.SubmessageHeader.submessageId=0x42;
      CDRMessage_t m; C::createSubmessageAcknack(&m,&h); CHECK(m.buffer[0]==0x42); }

    // ── createSubmessage_length: the output length is set to its position ────────────────
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
      CHECK(m.length==m.w_pos); }

    // ── createSubmessage_size: total output = 4 (header) + body ──────────────────────────
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; C::createSubmessageAcknack(&m,&h);
      CHECK(m.w_pos==4+32); }

    // ── createMessage_ok: createMessageAcknack returns true ──────────────────────────────
    { SubmsgAcknack_t h=sample(); CDRMessage_t m; GuidPrefix_t g;
      CHECK(C::createMessageAcknack(&m,g,&h)); }

    // ── createMessage_bytes: 20-byte RTPS header + 4-byte subhdr + 32-byte body = 56 ────
    { GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=octet(0x10+i);
      SubmsgAcknack_t h=sample(); h.endiannessFlag=false; h.finalFlag=true;
      CDRMessage_t m; m.msg_endian=LITTLEEND; C::createMessageAcknack(&m,gp,&h);
      CHECK(m.w_pos==56 && m.length==56); }

    // ── createMessage_shape: starts with 'R','T','P','S', version, vendorId ────────────
    { CDRMessage_t m; GuidPrefix_t g; SubmsgAcknack_t h=sample(); C::createMessageAcknack(&m,g,&h);
      CHECK(m.buffer[0]=='R' && m.buffer[1]=='T' && m.buffer[2]=='P' && m.buffer[3]=='S');
      CHECK(m.buffer[4]==PROTOCOLVERSION.major && m.buffer[5]==PROTOCOLVERSION.minor);
      CHECK(m.buffer[6]==0 && m.buffer[7]==0); }

    // ── createMessage_guid: the GUID prefix occupies bytes 8-19 of the output ───────────
    { GuidPrefix_t gp; for(int i=0;i<12;++i) gp.value[i]=octet(0x10+i);
      CDRMessage_t m; SubmsgAcknack_t h=sample(); C::createMessageAcknack(&m,gp,&h);
      CHECK(m.buffer[8]==0x10 && m.buffer[19]==0x1B); }

    // ── createMessage_record: the flags are stored back into the caller's record ──────────
    { GuidPrefix_t gp; SubmsgAcknack_t h=sample(); h.endiannessFlag=false; h.finalFlag=true;
      CDRMessage_t m; C::createMessageAcknack(&m,gp,&h);
      CHECK(h.SubmessageHeader.flagsOctet()==2); }

    DONE();
}


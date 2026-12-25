// Unit u16b21b206a: one check per CdrMessageReader / Heartbeat sentence implemented in this unit.
#include <cstring>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
};
}}
using B = std::vector<octet>;
static CDRMessage_t rm(const B& b, Endianness_t e, uint16_t pos = 0) {
    CDRMessage_t m; m.buffer = b; m.max_size = static_cast<uint16_t>(b.size()); m.w_pos = pos; m.msg_endian = e; return m;
}
int main() {
    MessageReceiver r;
    B b{1, 2, 3, 4, 5, 6, 7, 8, 9, 10};
    // readData: n octets from pos, no bound check, no advance (0 past the bytes).
    { CDRMessage_t m = rm(b, BIGEND, 8); m.max_size = 0; octet o[4];
      CHECK(r.readData(&m, o, 4) && o[0] == 9 && o[1] == 10 && o[2] == 0 && o[3] == 0 && m.w_pos == 8); }
    // readDataReversed: the same octets reversed.
    { CDRMessage_t m = rm(b, BIGEND, 1); octet o[4]; r.readDataReversed(&m, o, 4);
      CHECK(o[0] == 5 && o[1] == 4 && o[2] == 3 && o[3] == 2 && m.w_pos == 1); }
    // readInt32 / readUInt32: value decoded in the message byte order, any host; advance 4.
    { CDRMessage_t m = rm(b, BIGEND); int32_t v; CHECK(r.readInt32(&m, &v) && v == 0x01020304 && m.w_pos == 4); }
    { CDRMessage_t m = rm(b, LITTLEEND); uint32_t v; CHECK(r.readUInt32(&m, &v) && v == 0x04030201u && m.w_pos == 4); }
    { CDRMessage_t m = rm(B{0xFF, 0xFF, 0xFF, 0xFF, 0}, BIGEND); int32_t i; CDRMessage_t m2 = m; uint32_t u;
      CHECK(r.readInt32(&m, &i) && r.readUInt32(&m2, &u) && i == -1 && u == 0xFFFFFFFFu); }
    // Bound: fails with position unchanged when pos + n >= max_size; the last n octets are unreadable.
    { CDRMessage_t m = rm(B{1, 2, 3, 4}, BIGEND); int32_t v = 7; CHECK(!r.readInt32(&m, &v) && v == 7 && m.w_pos == 0); }
    { CDRMessage_t m = rm(b, BIGEND, 9); octet o = 0; CHECK(!r.readOctet(&m, &o) && m.w_pos == 9); }
    // readInt16: advance 2.
    { CDRMessage_t m = rm(b, LITTLEEND); int16_t v; CHECK(r.readInt16(&m, &v) && v == 0x0201 && m.w_pos == 2); }
    // readEntityId: verbatim, independent of byte order; advance 4.
    { for (Endianness_t e : {BIGEND, LITTLEEND}) { CDRMessage_t m = rm(b, e); EntityId_t id;
        CHECK(r.readEntityId(&m, &id) && id.value[0] == 1 && id.value[3] == 4 && m.w_pos == 4); } }
    // readSequenceNumber: needs pos + 8 < max_size; high then low; advance 8.
    { CDRMessage_t m = rm(b, BIGEND); SequenceNumber_t sn;
      CHECK(r.readSequenceNumber(&m, &sn) && sn.high == 0x01020304 && sn.low == 0x05060708u && m.w_pos == 8); }
    { CDRMessage_t m = rm(B(8, 0), BIGEND); SequenceNumber_t sn; CHECK(!r.readSequenceNumber(&m, &sn) && m.w_pos == 0); }
    // readOctet: one octet, advance 1.
    { CDRMessage_t m = rm(b, BIGEND, 3); octet o; CHECK(r.readOctet(&m, &o) && o == 4 && m.w_pos == 4); }
    // readParameterList: params in order, value octets of the announced length, sentinel skips 2.
    { B p{0x00, 0x15, 0x00, 0x02, 0xAA, 0xBB, 0x00, 0x70, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0xEE};
      CDRMessage_t m = rm(p, BIGEND); std::vector<Parameter_t> l;
      CHECK(r.readParameterList(&m, &l) && l.size() == 2 && l[0].pid == 0x15 && l[0].value == B({0xAA, 0xBB}) &&
            l[1].pid == 0x70 && l[1].value.empty() && m.w_pos == 14); }
    // readParameterList: a failed read aborts (false).
    { CDRMessage_t m = rm(B{0x00, 0x15, 0x00}, BIGEND); std::vector<Parameter_t> l; CHECK(!r.readParameterList(&m, &l)); }
    // extractHeader: absolute octets 0..3 against 'R','T','P','S' (whatever pos); false on mismatch;
    // otherwise true without filling the header.
    { B h{'R', 'T', 'P', 'S', 2, 1, 1, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7};
      CDRMessage_t m = rm(h, BIGEND, 12); Header_t H; H.guidPrefix.value[0] = 0x55;
      CHECK(MessageReceiverTestAccess::extract(r, &m, &H) && m.w_pos == 12);
      CHECK(H.version == PROTOCOLVERSION && H.vendorId.v == VENDORID_UNKNOWN.v && H.guidPrefix.value[0] == 0x55 && H.guidPrefix.value[1] == 0);
      for (int i = 0; i < 4; ++i) { B bad = h; bad[i] = 'X'; CDRMessage_t mb = rm(bad, BIGEND);
        CHECK(!MessageReceiverTestAccess::extract(r, &mb, &H)); }
      B shortB{'R', 'T', 'P'}; CDRMessage_t ms = rm(shortB, BIGEND); CHECK(!MessageReceiverTestAccess::extract(r, &ms, &H)); }
    // readSequenceNumber in a little-endian message: high (int32) then low (uint32), each decoded little-endian.
    { CDRMessage_t m = rm(b, LITTLEEND); SequenceNumber_t sn;
      CHECK(r.readSequenceNumber(&m, &sn) && sn.high == 0x04030201 && sn.low == 0x08070605u && m.w_pos == 8); }
    // readParameterList in a little-endian message: id and length decoded little-endian; sentinel 0x0001.
    { B p{0x15, 0x00, 0x01, 0x00, 0xCC, 0x01, 0x00, 0x00, 0x00, 0xEE};
      CDRMessage_t m = rm(p, LITTLEEND); std::vector<Parameter_t> l;
      CHECK(r.readParameterList(&m, &l) && l.size() == 1 && l[0].pid == 0x15 && l[0].value == B({0xCC}) && m.w_pos == 9); }
    // HEARTBEAT: the output length equals its position, for the submessage and the whole message.
    { SubmsgHeartbeat_t h; CDRMessage_t out; CHECK(CDRMessageCreator::createSubmessageHeartbeat(&out, &h));
      CHECK(out.w_pos == 32 && out.length == out.w_pos); }
    { SubmsgHeartbeat_t h; CDRMessage_t out; GuidPrefix_t g; g.value[0] = 9;
      CHECK(CDRMessageCreator::createMessageHeartbeat(&out, g, &h));
      CHECK(out.w_pos == 52 && out.length == 52 && out.buffer[0] == 'R' && out.buffer[8] == 9); }
    // HEARTBEAT body: the fresh temporary's initial order (BIGEND); no flag and no previous flags octet changes it.
    { SubmsgHeartbeat_t a, b; a.count = b.count = 0x01020304; b.endiannessFlag = false; b.finalFlag = true;
      b.livelinessFlag = true; b.SubmessageHeader.flags[0] = true; b.SubmessageHeader.flags[5] = true;
      CDRMessage_t ma, mb; CDRMessageCreator::createSubmessageHeartbeat(&ma, &a); CDRMessageCreator::createSubmessageHeartbeat(&mb, &b);
      CHECK(B(ma.buffer.begin() + 4, ma.buffer.end()) == B(mb.buffer.begin() + 4, mb.buffer.end()));
      CHECK(ma.buffer[28] == 1 && ma.buffer[31] == 4); }
    // HEARTBEAT flags: reset to 0, bits 0/1/2 = endianness/final/liveliness, no other bit; stored back.
    { for (int i = 0; i < 8; ++i) { SubmsgHeartbeat_t h; for (bool& f : h.SubmessageHeader.flags) f = true;
        h.endiannessFlag = i & 1; h.finalFlag = i & 2; h.livelinessFlag = i & 4; CDRMessage_t m;
        CDRMessageCreator::createSubmessageHeartbeat(&m, &h);
        CHECK(m.buffer[1] == i && h.SubmessageHeader.flagsOctet() == i); } }
    // HEARTBEAT header: the caller's id (not forced to HEARTBEAT); length 28 in the output's order.
    { SubmsgHeartbeat_t h; h.SubmessageHeader.submessageId = 0x42; CDRMessage_t le; le.msg_endian = LITTLEEND;
      CDRMessageCreator::createSubmessageHeartbeat(&le, &h); CHECK(le.buffer[0] == 0x42 && le.buffer[2] == 28 && le.buffer[3] == 0); }
    // createMessageHeartbeat: big-endian length field whatever the flags; 52 octets; record carries the flags.
    { SubmsgHeartbeat_t h; h.endiannessFlag = false; h.finalFlag = true; GuidPrefix_t g; CDRMessage_t m;
      CDRMessageCreator::createMessageHeartbeat(&m, g, &h);
      CHECK(m.w_pos == 52 && m.buffer[22] == 0 && m.buffer[23] == 28 && h.SubmessageHeader.flagsOctet() == 2); }
    // createSubmessageHeader: id, flags, then the length in the MESSAGE's order (flag 0 plays no part): 4 octets.
    { for (Endianness_t e : {BIGEND, LITTLEEND}) for (bool f0 : {true, false}) {
        SubmessageHeader_t sh; sh.submessageId = GAP; sh.flags[0] = f0; CDRMessage_t m; m.msg_endian = e;
        CHECK(CDRMessageCreator::createSubmessageHeader(&m, &sh, 0x0102) && m.w_pos == 4 && m.buffer[0] == GAP &&
              m.buffer[1] == (f0 ? 1 : 0) && m.buffer[2] == (e == BIGEND ? 1 : 2) && m.buffer[3] == (e == BIGEND ? 2 : 1)); } }
    DONE();
}

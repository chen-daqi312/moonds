// Unit ub03743258c: one block per theory sentence of HeartbeatSubmessageSerialization.
// Each block is tagged with the sentence it checks and the Lean theorem(s) that sentence names.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
static B slice(const B& b, size_t from, size_t n) { return B(b.begin() + from, b.begin() + from + n); }
static B tail(const B& b, size_t from) { return B(b.begin() + from, b.end()); }
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }

// A HEARTBEAT record: previous flag 0 = oldF0, flags 1..7 set, the given endianness/final/liveliness.
static SubmsgHeartbeat_t hb(bool oldF0, bool endianness, bool fin = false, bool live = false) {
    SubmsgHeartbeat_t h;
    h.SubmessageHeader.flags[0] = oldF0;
    for (int i = 1; i < 8; ++i) h.SubmessageHeader.flags[i] = true;
    h.endiannessFlag = endianness; h.finalFlag = fin; h.livelinessFlag = live;
    h.readerId = EntityId_t(0, 0, 1, 0x04); h.writerId = EntityId_t(0, 0, 1, 0x03);
    h.firstSN = {0, 3}; h.lastSN = {0, 7}; h.count = 0x01020304;
    return h;
}
static B sub(SubmsgHeartbeat_t* h, bool* ok = nullptr) {
    CDRMessage_t m; bool r = C::createSubmessageHeartbeat(&m, h); if (ok) *ok = r; return bytes(m);
}
static B sub(SubmsgHeartbeat_t h) { return sub(&h); }
static B body(const SubmsgHeartbeat_t& h) { return tail(sub(h), 4); }
static B hdr(const GuidPrefix_t& gp) { Header_t h; h.guidPrefix = gp; CDRMessage_t m; C::createHeader(&m, &h); return bytes(m); }

int main() {
    const B READER{0, 0, 1, 0x04}, WRITER{0, 0, 1, 0x03};
    const B FIRST_BE{0, 0, 0, 0, 0, 0, 0, 3}, FIRST_LE{0, 0, 0, 0, 3, 0, 0, 0};
    const B LAST_BE{0, 0, 0, 0, 0, 0, 0, 7}, LAST_LE{0, 0, 0, 0, 7, 0, 0, 0};
    const B COUNT_BE{1, 2, 3, 4}, COUNT_LE{4, 3, 2, 1};

    // ---------------- Source semantics ----------------
    // [Heartbeat] Previous header flag 0 set → the body is BIGEND.  → endian_from_old_flag_set
    { B b = body(hb(true, false)); CHECK(slice(b, 8, 8) == FIRST_BE && slice(b, 24, 4) == COUNT_BE); }
    // [Heartbeat] Previous header flag 0 clear → the body is LITTLEEND.  → endian_from_old_flag_clear
    { B b = body(hb(false, true)); CHECK(slice(b, 8, 8) == FIRST_BE && slice(b, 24, 4) == COUNT_BE); }  // superseded by HeartbeatSubmessage.body_flag_independent: no flag changes the body
    // [Heartbeat] The byte order is read before the flags are updated, so endiannessFlag does not affect this call.  → body_ignores_endiannessFlag
    { CHECK(body(hb(true, true)) == body(hb(true, false))); CHECK(body(hb(false, true)) == body(hb(false, false))); }
    // [Heartbeat] On the updated record the byte order equals endiannessFlag (a second serialization is consistent).  → endian_after_update, updated_idem
    { for (bool e : {true, false}) { SubmsgHeartbeat_t h = hb(!e, e); sub(&h);
        B second = sub(&h); CHECK(slice(tail(second, 4), 8, 8) == FIRST_BE);  // body_flag_independent
        CHECK(sub(&h) == second); } }
    // [Heartbeat] The body starts with readerId then writerId.  → body_starts_with_ids
    { for (bool f : {true, false}) { B b = body(hb(f, f)); CHECK(slice(b, 0, 4) == READER && slice(b, 4, 4) == WRITER); } }
    // [Heartbeat] firstSN follows at offset 8.  → firstSN_at_8
    { for (bool f : {true, false}) { SubmsgHeartbeat_t h = hb(f, f); CDRMessage_t m;  // the temporary's initial order
        C::addSequenceNumber(&m, &h.firstSN); CHECK(slice(body(h), 8, 8) == bytes(m)); } }
    // [Heartbeat] lastSN follows at offset 16.  → lastSN_at_16
    { CHECK(slice(body(hb(true, true)), 16, 8) == LAST_BE); CHECK(slice(body(hb(false, true)), 16, 8) == LAST_BE); }
    // [Heartbeat] count (CDR long) is the last four bytes.  → count_last
    { B b = body(hb(true, true)); CHECK(tail(b, b.size() - 4) == COUNT_BE); }
    // [Heartbeat] The body is 28 bytes.  → hbBody_length
    { for (int i = 0; i < 4; ++i) CHECK(body(hb(i & 1, i & 2)).size() == 28u); CHECK(RTPSMESSAGE_HEARTBEAT_BODY_SIZE == 28); }
    // [Heartbeat] Afterwards flag 0 is endiannessFlag.  → flag0
    { for (bool o : {true, false}) for (bool e : {true, false}) { SubmsgHeartbeat_t h = hb(o, e); sub(&h); CHECK(h.SubmessageHeader.flags[0] == e); } }
    // [Heartbeat] Afterwards flag 1 is finalFlag.  → flag1
    { for (bool f : {true, false}) { SubmsgHeartbeat_t h = hb(true, true, f, !f); sub(&h); CHECK(h.SubmessageHeader.flags[1] == f); } }
    // [Heartbeat] Afterwards flag 2 is livelinessFlag.  → flag2
    { for (bool l : {true, false}) { SubmsgHeartbeat_t h = hb(true, true, !l, l); sub(&h); CHECK(h.SubmessageHeader.flags[2] == l); } }
    // [Heartbeat] Afterwards flags 3..7 are false.  → flags_high_clear
    { SubmsgHeartbeat_t h = hb(true, true, true, true); sub(&h); for (int i = 3; i < 8; ++i) CHECK(!h.SubmessageHeader.flags[i]); }
    // [Heartbeat] The submessage kind is untouched.  → kind_unchanged
    { SubmsgHeartbeat_t h = hb(true, false); sub(&h); CHECK(h.SubmessageHeader.submessageId == HEARTBEAT); CHECK(sub(h)[0] == HEARTBEAT); }
    // [Heartbeat] The record is modified in place.  → createSubmessageHeartbeat_record
    { SubmsgHeartbeat_t h = hb(false, true, true, false); sub(&h);
      CHECK(h.SubmessageHeader.flags[0] && h.SubmessageHeader.flags[1] && !h.SubmessageHeader.flags[2]);
      CHECK(h.firstSN.low == 3 && h.lastSN.low == 7 && h.count == 0x01020304); }
    // [Heartbeat] The submessage header (new flags, length 28) is written, then the body is appended.  → createSubmessageHeartbeat_layout
    { SubmsgHeartbeat_t h = hb(true, false, true, true); const B bodyBefore = body(h); B s = sub(&h);
      CHECK(s == cat(B{h.SubmessageHeader.submessageId, h.SubmessageHeader.flagsOctet(), 0, 28}, bodyBefore)); CHECK(s.size() == 32u); }  // length in the output's order
    // [Heartbeat] createSubmessageHeartbeat returns true.  → createSubmessageHeartbeat_ok
    { for (int i = 0; i < 8; ++i) { SubmsgHeartbeat_t h = hb(i & 1, i & 2, i & 4); bool ok = false; sub(&h, &ok); CHECK(ok); } }
    // [Heartbeat] createMessageHeartbeat writes the RTPS header with the 12-octet GUID prefix, then the submessage.  → createMessageHeartbeat_layout
    { GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0xA0 + i);
      SubmsgHeartbeat_t h = hb(true, false); SubmsgHeartbeat_t h2 = h; const B s = sub(&h2);
      CDRMessage_t m; C::createMessageHeartbeat(&m, gp, &h); B out = bytes(m);
      CHECK(out == cat(hdr(gp), s)); CHECK(out.size() == 20u + 32u); CHECK(slice(out, 8, 12) == B(gp.value.begin(), gp.value.end())); }
    // [Heartbeat] createMessageHeartbeat returns true.  → createMessageHeartbeat_ok
    { GuidPrefix_t gp; SubmsgHeartbeat_t h = hb(false, false); CDRMessage_t m; CHECK(C::createMessageHeartbeat(&m, gp, &h)); }

    // ---------------- Statement coverage ----------------
    // [Heartbeat] createMessageHeartbeat: a default RTPS header gets the first 12 octets of the given prefix and is written first.  → createMessageHeartbeat_layout
    { GuidPrefix_t gp; gp.value.fill(0x5A); SubmsgHeartbeat_t h = hb(true, true); CDRMessage_t m; C::createMessageHeartbeat(&m, gp, &h);
      B out = bytes(m); CHECK(slice(out, 0, 20) == hdr(gp)); CHECK(out[0] == 'R' && out[3] == 'S' && out[4] == 2 && out[5] == 1); }
    // [Heartbeat] createMessageHeartbeat: the HEARTBEAT submessage is built in a fresh buffer and appended after the header.  → createMessageHeartbeat_layout
    { GuidPrefix_t gp; SubmsgHeartbeat_t a = hb(false, true), b = a; CDRMessage_t m; C::createMessageHeartbeat(&m, gp, &a);
      CHECK(tail(bytes(m), 20) == sub(&b)); }
    // [Heartbeat] createMessageHeartbeat: no step fails, so the result is true.  → createMessageHeartbeat_ok
    { GuidPrefix_t gp; for (bool f : {true, false}) { SubmsgHeartbeat_t h = hb(f, !f, f, f); CDRMessage_t m; CHECK(C::createMessageHeartbeat(&m, gp, &h)); } }
    // [Heartbeat] (superseded by HeartbeatSubmessage: the body uses the temporary's initial order, whatever the flags.)  → endian_from_old_flag_set, endian_from_old_flag_clear
    { CHECK(slice(body(hb(true, false)), 16, 8) == LAST_BE); CHECK(slice(body(hb(false, true)), 16, 8) == LAST_BE); }
    // [Heartbeat] createSubmessageHeartbeat: readerId then writerId are written first.  → body_starts_with_ids
    { B b = body(hb(false, false)); CHECK(slice(b, 0, 8) == cat(READER, WRITER)); }
    // [Heartbeat] createSubmessageHeartbeat: firstSN is written.  → firstSN_at_8
    { SubmsgHeartbeat_t h = hb(true, true); h.firstSN = {1, 2}; CHECK(slice(body(h), 8, 8) == (B{0, 0, 0, 1, 0, 0, 0, 2})); }
    // [Heartbeat] createSubmessageHeartbeat: lastSN is written.  → lastSN_at_16
    { SubmsgHeartbeat_t h = hb(true, true); h.lastSN = {5, 6}; CHECK(slice(body(h), 16, 8) == (B{0, 0, 0, 5, 0, 0, 0, 6})); }
    // [Heartbeat] createSubmessageHeartbeat: count is written as a CDR long.  → count_last
    { SubmsgHeartbeat_t h = hb(false, true); h.count = -2; CHECK(slice(body(h), 24, 4) == (B{0xFF, 0xFF, 0xFF, 0xFE})); }
    // [Heartbeat] createSubmessageHeartbeat: flags 0, 1, 2 take endiannessFlag, finalFlag, livelinessFlag.  → flag0, flag1, flag2
    { for (int i = 0; i < 8; ++i) { SubmsgHeartbeat_t h = hb(!(i & 1), i & 1, i & 2, i & 4); sub(&h);
        CHECK(h.SubmessageHeader.flags[0] == bool(i & 1) && h.SubmessageHeader.flags[1] == bool(i & 2) && h.SubmessageHeader.flags[2] == bool(i & 4)); } }
    // [Heartbeat] createSubmessageHeartbeat: the remaining flags (from 3 to 7) are cleared.  → flags_high_clear
    { SubmsgHeartbeat_t h = hb(false, false); sub(&h); bool any = false; for (int i = 3; i < 8; ++i) any |= h.SubmessageHeader.flags[i]; CHECK(!any); }
    // [Heartbeat] createSubmessageHeartbeat: the submessage header is written with the body's w_pos as length.  → createSubmessageHeartbeat_layout, hbBody_length
    { for (bool f : {true, false}) { SubmsgHeartbeat_t h = hb(f, f); B s = sub(&h); uint16_t len = uint16_t(s[2] << 8 | s[3]);  // output order: BIGEND
        CHECK(len == 28 && h.SubmessageHeader.submessageLength == 28); } }
    // [Heartbeat] createSubmessageHeartbeat: the body is appended and the record keeps its new flags.  → createSubmessageHeartbeat_layout, createSubmessageHeartbeat_record
    { SubmsgHeartbeat_t h = hb(true, false, true, false); CDRMessage_t m; m.buffer.resize(4, 0xEE); m.w_pos = 4;
      const B b = body(h); C::createSubmessageHeartbeat(&m, &h); B out = bytes(m);
      CHECK(slice(out, 0, 4) == B(4, 0xEE)); CHECK(tail(out, 8) == b); CHECK(!h.SubmessageHeader.flags[0] && h.SubmessageHeader.flags[1]); }
    // [Heartbeat] createSubmessageHeartbeat: the result is true.  → createSubmessageHeartbeat_ok
    { SubmsgHeartbeat_t h = hb(true, true); CDRMessage_t m; CHECK(C::createSubmessageHeartbeat(&m, &h)); }
    DONE();
}


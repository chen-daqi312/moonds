// Unit ucf599c74c6: one block per theory sentence of GapSubmessageSerialization.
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

// A GAP record: previous flag 0 = oldF0, flags 1..7 set, the given endiannessFlag, `words` bitmap words.
static SubmsgGap_t gap(bool oldF0, bool endianness, size_t words) {
    SubmsgGap_t g;
    g.SubmessageHeader.flags[0] = oldF0;
    for (int i = 1; i < 8; ++i) g.SubmessageHeader.flags[i] = true;
    g.endiannessFlag = endianness;
    g.readerId = EntityId_t(0, 0, 1, 0x04); g.writerId = EntityId_t(0, 0, 1, 0x03);
    g.gapStart = {0, 5};
    g.gapList.base = {0, 9}; g.gapList.numBits = 32 * static_cast<uint32_t>(words);
    for (size_t i = 0; i < words; ++i) g.gapList.bitmap.push_back(0x01020304u + static_cast<uint32_t>(i));
    return g;
}
static B sub(SubmsgGap_t* g) { CDRMessage_t m; C::createSubmessageGap(&m, g); return bytes(m); }
static B sub(SubmsgGap_t g) { return sub(&g); }
static B body(const SubmsgGap_t& g) { return tail(sub(g), 4); }

int main() {
    const B READER{0, 0, 1, 0x04}, WRITER{0, 0, 1, 0x03};
    const B START_BE{0, 0, 0, 0, 0, 0, 0, 5}, START_LE{0, 0, 0, 0, 5, 0, 0, 0};

    // [Gap] Previous header flag 0 set → the body is BIGEND.  → endian_from_old_flag_set
    { CHECK(slice(body(gap(true, false, 0)), 8, 8) == START_BE); }
    // [Gap] Previous header flag 0 clear → the body is LITTLEEND.  → endian_from_old_flag_clear
    { CHECK(slice(body(gap(false, true, 0)), 8, 8) == START_LE); }
    // [Gap] The byte order is read before the flags are updated, so endiannessFlag does not affect this call.  → body_ignores_endiannessFlag
    { CHECK(body(gap(true, true, 2)) == body(gap(true, false, 2))); CHECK(body(gap(false, true, 2)) == body(gap(false, false, 2))); }
    // [Gap] On the updated record the byte order equals endiannessFlag.  → endian_after_update
    { for (bool e : {true, false}) { SubmsgGap_t g = gap(!e, e, 1); sub(&g);  // first call updates flag 0
        CHECK(slice(tail(sub(&g), 4), 8, 8) == (e ? START_BE : START_LE)); } }
    // [Gap] The body starts with readerId then writerId.  → body_starts_with_ids
    { for (bool f : {true, false}) { B b = body(gap(f, f, 1)); CHECK(slice(b, 0, 4) == READER && slice(b, 4, 4) == WRITER); } }
    // [Gap] gapStart (8 bytes) follows at offset 8.  → snBytes_length, gapStart_at_8
    { CDRMessage_t m; SubmsgGap_t g = gap(true, true, 0); C::addSequenceNumber(&m, &g.gapStart); CHECK(m.w_pos == 8);
      CHECK(slice(body(g), 8, 8) == bytes(m)); }
    // [Gap] gapList (SequenceNumberSet) is everything from offset 16.  → snSetBytes_length, gapList_from_16
    { for (size_t w : {0u, 1u, 3u}) { SubmsgGap_t g = gap(true, true, w); CDRMessage_t m; C::addSequenceNumberSet(&m, &g.gapList);
        CHECK(m.w_pos == 12 + 4 * w); CHECK(tail(body(g), 16) == bytes(m)); } }
    // [Gap] The body is 28 bytes plus 4 per bitmap word.  → gapBody_length
    { for (size_t w = 0; w <= 8; ++w) CHECK(body(gap(w & 1, true, w)).size() == 28 + 4 * w); }
    // [Gap] Afterwards flag 0 is endiannessFlag.  → flag0
    { for (bool o : {true, false}) for (bool e : {true, false}) { SubmsgGap_t g = gap(o, e, 0); sub(&g);
        CHECK(g.SubmessageHeader.flags[0] == e); } }
    // [Gap] Afterwards flags 1..7 are false.  → flags_high_clear
    { SubmsgGap_t g = gap(true, true, 1); sub(&g); for (int i = 1; i < 8; ++i) CHECK(!g.SubmessageHeader.flags[i]); }
    // [Gap] The submessage kind is untouched.  → kind_unchanged
    { SubmsgGap_t g = gap(true, false, 1); sub(&g); CHECK(g.SubmessageHeader.submessageId == GAP); }
    // [Gap] The record is modified in place.  → createSubmessageGap_record
    { SubmsgGap_t g = gap(true, false, 2); const SubmsgGap_t before = g; sub(&g);
      CHECK(g.SubmessageHeader.flags[0] != before.SubmessageHeader.flags[0]);
      CHECK(g.readerId.value == before.readerId.value && g.gapList.bitmap == before.gapList.bitmap); }
    // [Gap] The submessage header (new flags, body length) is written, then the body is appended.  → createSubmessageGap_layout
    { SubmsgGap_t g = gap(true, false, 2); B s = sub(&g);
      CHECK(s[0] == GAP); CHECK(s[1] == 0x00);            // new flags: endiannessFlag=false, 1..7 cleared
      CHECK(s[3] * 256u + s[2] == s.size() - 4); }        // length in the new flag-0 order (little)
    // [Gap] createSubmessageGap returns true.  → createSubmessageGap_ok
    { SubmsgGap_t g = gap(false, false, 0); CDRMessage_t m; CHECK(C::createSubmessageGap(&m, &g)); }
    // [Gap] createMessageGap writes the RTPS header with the 12-octet GUID prefix, then the submessage.  → createMessageGap_layout
    { GuidPrefix_t p; for (int i = 0; i < 12; ++i) p.value[i] = static_cast<octet>(0x40 + i);
      SubmsgGap_t g = gap(true, true, 1); CDRMessage_t m; C::createMessageGap(&m, p, &g); B all = bytes(m);
      CHECK((slice(all, 0, 4) == B{'R', 'T', 'P', 'S'})); CHECK(slice(all, 8, 12) == B(p.value.begin(), p.value.end()));
      CHECK(tail(all, 20) == sub(gap(true, true, 1))); }
    // [Gap] createMessageGap returns true.  → createMessageGap_ok
    { GuidPrefix_t p; SubmsgGap_t g = gap(false, true, 3); CDRMessage_t m; CHECK(C::createMessageGap(&m, p, &g)); }

    // ---- Statement coverage of GapMsg.hpp ----
    // [Gap] createMessageGap: a default RTPS header gets the first 12 octets of the given prefix and is written first.  → createMessageGap_layout
    { GuidPrefix_t p; p.value.fill(0x77); SubmsgGap_t g = gap(true, true, 0); CDRMessage_t m, h0;
      C::createMessageGap(&m, p, &g); Header_t h; h.guidPrefix = p; C::createHeader(&h0, &h); CHECK(slice(bytes(m), 0, 20) == bytes(h0)); }
    // [Gap] createMessageGap: the GAP submessage is built in a fresh buffer and appended after the header.  → createMessageGap_layout
    { GuidPrefix_t p; CDRMessage_t m; C::addOctet(&m, 0xEE); m.msg_endian = LITTLEEND; SubmsgGap_t g = gap(true, true, 1);
      C::createMessageGap(&m, p, &g); B all = bytes(m); CHECK(all[0] == 0xEE); CHECK(tail(all, 21) == sub(gap(true, true, 1))); }
    // [Gap] createMessageGap: no step fails, so the result is true.  → createMessageGap_ok
    { GuidPrefix_t p; SubmsgGap_t g = gap(true, false, 8); CDRMessage_t m; CHECK(C::createMessageGap(&m, p, &g)); }
    // [Gap] createSubmessageGap: the body's byte order comes from the current header flag 0.  → endian_from_old_flag_set, endian_from_old_flag_clear
    { CHECK(slice(body(gap(true, false, 0)), 8, 8) == START_BE); CHECK(slice(body(gap(false, true, 0)), 8, 8) == START_LE); }
    // [Gap] createSubmessageGap: readerId then writerId are written first.  → body_starts_with_ids
    { B b = body(gap(true, true, 0)); CHECK(slice(b, 0, 8) == B({0, 0, 1, 0x04, 0, 0, 1, 0x03})); }
    // [Gap] createSubmessageGap: gapStart is written.  → gapStart_at_8
    { SubmsgGap_t g = gap(true, true, 0); g.gapStart = {1, 2}; CHECK((slice(body(g), 8, 8) == B{0, 0, 0, 1, 0, 0, 0, 2})); }
    // [Gap] createSubmessageGap: gapList is written as a SequenceNumberSet.  → gapList_from_16
    { B b = body(gap(true, true, 1)); CHECK((tail(b, 16) == B{0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 32, 1, 2, 3, 4})); }
    // [Gap] createSubmessageGap: flag 0 takes endiannessFlag.  → flag0
    { SubmsgGap_t g = gap(false, true, 0); sub(&g); CHECK(g.SubmessageHeader.flags[0]); }
    // [Gap] createSubmessageGap: the remaining flags (from 1 to 7) are cleared.  → flags_high_clear
    { SubmsgGap_t g = gap(false, true, 0); B s = sub(&g); CHECK(s[1] == 0x01); CHECK(g.SubmessageHeader.flagsOctet() == 0x01); }
    // [Gap] createSubmessageGap: the submessage header is written with the body's w_pos as length.  → createSubmessageGap_layout, gapBody_length
    { SubmsgGap_t g = gap(false, true, 3); B s = sub(&g); CHECK(s[2] * 256u + s[3] == 28 + 12); CHECK(s.size() == 4 + 40u); }
    // [Gap] createSubmessageGap: the body is appended and the record keeps its new flags.  → createSubmessageGap_layout, createSubmessageGap_record
    { CDRMessage_t m; C::addULong(&m, 0xCAFEBABEu); SubmsgGap_t g = gap(true, false, 1); C::createSubmessageGap(&m, &g);
      B all = bytes(m); CHECK((slice(all, 0, 4) == B{0xCA, 0xFE, 0xBA, 0xBE})); CHECK(all.size() == 4 + 4 + 32u);
      CHECK(!g.SubmessageHeader.flags[0]); for (int i = 1; i < 8; ++i) CHECK(!g.SubmessageHeader.flags[i]); }
    // [Gap] createSubmessageGap: the result is true.  → createSubmessageGap_ok
    { SubmsgGap_t g = gap(true, true, 2); CDRMessage_t m; CHECK(C::createSubmessageGap(&m, &g)); }

    DONE();
}


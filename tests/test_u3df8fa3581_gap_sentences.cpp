// Unit u3df8fa3581: one block per sentence of the GapSubmessage theory (createSubmessageGap,
// createMessageGap). Each block names the theorems it exercises.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static SubmsgGap_t gap(uint32_t words) {
    SubmsgGap_t h;
    h.readerId.value = {{0x11, 0x12, 0x13, 0x14}};
    h.writerId.value = {{0x21, 0x22, 0x23, 0x24}};
    h.gapStart.high = 0x01020304; h.gapStart.low = 0x05060708;
    h.gapList.base.high = 0; h.gapList.base.low = 0x0A0B0C0D;
    h.gapList.numBits = 32 * words;
    for (uint32_t i = 0; i < words; ++i) h.gapList.bitmap.push_back(0xA0000000u + i);
    return h;
}
static B be32(uint32_t n) { return {octet(n >> 24), octet(n >> 16), octet(n >> 8), octet(n)}; }
// body e0 h (e0 = BIGEND: a fresh temporary starts big-endian)
static B body(const SubmsgGap_t& h) {
    B b(h.readerId.value.begin(), h.readerId.value.end());
    b.insert(b.end(), h.writerId.value.begin(), h.writerId.value.end());
    for (uint32_t w : {uint32_t(h.gapStart.high), h.gapStart.low, uint32_t(h.gapList.base.high),
                       h.gapList.base.low, h.gapList.numBits}) { B x = be32(w); b.insert(b.end(), x.begin(), x.end()); }
    for (uint32_t w : h.gapList.bitmap) { B x = be32(w); b.insert(b.end(), x.begin(), x.end()); }
    return b;
}

int main() {
    // Sentence 1. The body is serialized into a fresh temporary before any flag is looked at:
    // readerId (4), writerId (4), gapStart (8), gapList (base 8, numBits 4, 4 per bitmap word),
    // in the temporary's initial endianness; there is no count field, and the flag never changes
    // the body.  → body_flag_independent, body_length, body_ids, body_gapStart, snsetBytes_length
    for (uint32_t words = 0; words < 4; ++words)
        for (int e = 0; e < 2; ++e)
            for (int old = 0; old < 256; old += 51) {
                SubmsgGap_t h = gap(words); h.endiannessFlag = e;
                for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = (old >> k) & 1;
                CDRMessage_t m; C::createSubmessageGap(&m, &h);
                B got(m.buffer.begin() + 4, m.buffer.end());
                CHECK(got == body(h));                                   // flag-independent
                CHECK(got.size() == 28 + 4 * words);                     // body_length (no count)
                CHECK(B(got.begin(), got.begin() + 4) == B({0x11, 0x12, 0x13, 0x14}));   // body_ids
                CHECK(B(got.begin() + 8, got.begin() + 16) == B({1, 2, 3, 4, 5, 6, 7, 8})); // gapStart
            }

    // Sentence 2. The flags octet is reset to 0 and then, in a loop executed 8 times, bit 0 is set
    // when endiannessFlag holds; the temporary's endianness becomes BIGEND when endiannessFlag
    // holds, LITTLEEND otherwise. One pass equals eight passes. No other flag bit exists.
    // → flagStep_zero, flagStep_fix, flagLoop_fix, flagLoop_pos, flagLoop_eight, bit0_iff,
    //   flags_lt_2, endian_big_iff
    for (int f = 0; f < 2; ++f) {
        for (int passes = 1; passes <= 8; ++passes) {
            SubmsgGap_t h = gap(1); h.endiannessFlag = f;
            Endianness_t t = f ? LITTLEEND : BIGEND;                 // start from the other order
            for (int i = 0; i < passes; ++i) C::gapFlagStep(&h, &t);
            CHECK(h.SubmessageHeader.flagsOctet() == f);              // flagLoop_pos
            CHECK(t == (f ? BIGEND : LITTLEEND));                     // endian_big_iff
        }
        SubmsgGap_t h = gap(1); h.endiannessFlag = f;
        for (bool& x : h.SubmessageHeader.flags) x = true;            // stale bits before the call
        CDRMessage_t m; C::createSubmessageGap(&m, &h);
        CHECK(m.buffer[1] % 2 == f);                                  // bit0_iff
        CHECK(m.buffer[1] < 2);                                       // flags_lt_2 (reset to 0 first)
    }

    // Sentence 3. The computed flags are stored back into the caller's submessage header.
    // → createSubmessage_record
    for (int f = 0; f < 2; ++f) {
        SubmsgGap_t h = gap(2); h.endiannessFlag = f;
        for (bool& x : h.SubmessageHeader.flags) x = true;
        const SubmsgGap_t before = h;
        CDRMessage_t m; C::createSubmessageGap(&m, &h);
        CHECK(h.SubmessageHeader.flagsOctet() == f);
        CHECK(h.endiannessFlag == before.endiannessFlag && h.gapList.bitmap == before.gapList.bitmap &&
              h.SubmessageHeader.submessageId == before.SubmessageHeader.submessageId);
    }

    // Sentence 4. A submessage header (id as given by the caller, flags, body length) and the body
    // are written to the output, whose length is set to its position; the result is always true.
    // → createSubmessage_ok, createSubmessage_bytes, createSubmessage_id, createSubmessage_length,
    //   createSubmessage_size
    for (int oe = 0; oe < 2; ++oe)
        for (uint32_t words = 0; words < 3; ++words) {
            SubmsgGap_t h = gap(words); h.SubmessageHeader.submessageId = 0x7E;   // not GAP
            CDRMessage_t m; m.msg_endian = oe ? LITTLEEND : BIGEND;
            C::addOctet(&m, 0xEE); C::addOctet(&m, 0xEF);                         // previous bytes
            CHECK(C::createSubmessageGap(&m, &h));
            const uint16_t len = static_cast<uint16_t>(28 + 4 * words);
            B want = {0xEE, 0xEF, 0x7E, 1};
            if (oe) { want.push_back(octet(len)); want.push_back(octet(len >> 8)); }
            else { want.push_back(octet(len >> 8)); want.push_back(octet(len)); }
            B b = body(h); want.insert(want.end(), b.begin(), b.end());
            CHECK(m.buffer == want);                                  // createSubmessage_bytes / _id
            CHECK(m.buffer.size() == 2 + 32 + 4 * words);             // createSubmessage_size
            CHECK(m.length == m.w_pos && m.w_pos == m.buffer.size()); // createSubmessage_length
        }

    // Sentence 5. createMessageGap writes a default RTPS header (protocol version, vendor unknown)
    // with the GUID prefix, builds the submessage in a fresh big-endian temporary, appends it and
    // sets the length to the position.
    // → createMessage_ok, createMessage_bytes, createMessage_shape, createMessage_guid,
    //   createMessage_record
    for (uint32_t words = 0; words < 3; ++words) {
        GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = octet(0xC0 + i);
        SubmsgGap_t h = gap(words); h.endiannessFlag = false;
        CDRMessage_t m; m.msg_endian = LITTLEEND;                     // output order not used for the sub
        CHECK(C::createMessageGap(&m, g, &h));
        B want = {'R', 'T', 'P', 'S', PROTOCOLVERSION.major, PROTOCOLVERSION.minor, 0, 0};
        want.insert(want.end(), g.value.begin(), g.value.end());
        const uint16_t len = static_cast<uint16_t>(28 + 4 * words);
        B sub = {GAP, 0, octet(len >> 8), octet(len)};                // big-endian length field
        B b = body(h); sub.insert(sub.end(), b.begin(), b.end());
        want.insert(want.end(), sub.begin(), sub.end());
        CHECK(m.buffer == want);                                      // createMessage_bytes
        CHECK(m.buffer.size() == 52 + 4 * words && m.length == m.buffer.size());   // _shape
        CHECK(B(m.buffer.begin() + 8, m.buffer.begin() + 20) == B(g.value.begin(), g.value.end())); // _guid
        CHECK(h.SubmessageHeader.flagsOctet() == 0);                  // createMessage_record
    }
    DONE();
}


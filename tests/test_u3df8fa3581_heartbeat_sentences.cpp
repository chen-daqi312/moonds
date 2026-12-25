// Unit u3df8fa3581: one block per sentence of the HeartbeatSubmessage theory
// (createSubmessageHeartbeat, createMessageHeartbeat). Each block names its theorems.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static SubmsgHeartbeat_t hb(int bits) {   // bits: endianness | final<<1 | liveliness<<2
    SubmsgHeartbeat_t h;
    h.readerId.value = {{0x31, 0x32, 0x33, 0x34}};
    h.writerId.value = {{0x41, 0x42, 0x43, 0x44}};
    h.firstSN.high = 0; h.firstSN.low = 3;
    h.lastSN.high = 1; h.lastSN.low = 0xFFFFFFFEu;
    h.count = 0x0A0B0C0D;
    h.endiannessFlag = bits & 1; h.finalFlag = (bits >> 1) & 1; h.livelinessFlag = (bits >> 2) & 1;
    return h;
}
static const B kBody = {0x31, 0x32, 0x33, 0x34, 0x41, 0x42, 0x43, 0x44,
                        0, 0, 0, 0, 0, 0, 0, 3,
                        0, 0, 0, 1, 0xFF, 0xFF, 0xFF, 0xFE,
                        0x0A, 0x0B, 0x0C, 0x0D};

int main() {
    // Sentence 1. The body is serialized into a fresh temporary before any flag is looked at:
    // readerId (4), writerId (4), firstSN (8), lastSN (8), count (4) = 28 octets, in the
    // temporary's initial endianness; the flags therefore never change the body bytes.
    // → body_flag_independent, body_length, body_ids, body_count, snBytes_length
    for (int bits = 0; bits < 8; ++bits)
        for (int old = 0; old < 256; old += 85) {
            SubmsgHeartbeat_t h = hb(bits);
            for (int k = 0; k < 8; ++k) h.SubmessageHeader.flags[k] = (old >> k) & 1;
            CDRMessage_t m; C::createSubmessageHeartbeat(&m, &h);
            B got(m.buffer.begin() + 4, m.buffer.end());
            CHECK(got == kBody && got.size() == 28);
            const uint32_t cnt = (uint32_t(got[24]) << 24) | (uint32_t(got[25]) << 16) | (uint32_t(got[26]) << 8) | got[27];
            CHECK(cnt == 0x0A0B0C0Du);                                // body_count decodes back
        }

    // Sentence 2. The flags octet is reset to 0 and then, in a loop executed 8 times, bit 0 is set
    // when endiannessFlag holds, bit 1 when finalFlag holds and bit 2 when livelinessFlag holds;
    // the temporary's endianness becomes BIGEND when endiannessFlag holds, LITTLEEND otherwise.
    // The loop is idempotent: one pass gives the same result as eight.
    // → flagStep_zero, flagStep_fix, flagLoop_fix, flagLoop_pos, flagLoop_eight, bit0_iff,
    //   bit1_iff, bit2_iff, flags_lt_8, endian_big_iff
    for (int bits = 0; bits < 8; ++bits) {
        for (int passes = 1; passes <= 8; ++passes) {
            SubmsgHeartbeat_t h = hb(bits);
            Endianness_t t = (bits & 1) ? LITTLEEND : BIGEND;
            for (int i = 0; i < passes; ++i) C::heartbeatFlagStep(&h, &t);
            CHECK(h.SubmessageHeader.flagsOctet() == bits);
            CHECK(t == ((bits & 1) ? BIGEND : LITTLEEND));
        }
        SubmsgHeartbeat_t h = hb(bits);
        for (bool& x : h.SubmessageHeader.flags) x = true;            // stale bits are cleared
        CDRMessage_t m; C::createSubmessageHeartbeat(&m, &h);
        const octet f = m.buffer[1];
        CHECK((f & 1) == (bits & 1) && ((f >> 1) & 1) == ((bits >> 1) & 1) && ((f >> 2) & 1) == ((bits >> 2) & 1));
        CHECK(f < 8);
    }

    // Sentence 3. The computed flags are stored back into the caller's submessage header.
    // → createSubmessage_record
    for (int bits = 0; bits < 8; ++bits) {
        SubmsgHeartbeat_t h = hb(bits); for (bool& x : h.SubmessageHeader.flags) x = true;
        CDRMessage_t m; C::createSubmessageHeartbeat(&m, &h);
        CHECK(h.SubmessageHeader.flagsOctet() == bits && h.count == 0x0A0B0C0D);
    }

    // Sentence 4. Then a submessage header (id taken from the caller's header as given, flags, body
    // length) is written to the output, followed by the body; the output length is set to its
    // position. The function always returns true.
    // → createSubmessage_ok, createSubmessage_bytes, createSubmessage_id, createSubmessage_length,
    //   createSubmessage_size
    for (int oe = 0; oe < 2; ++oe) {
        SubmsgHeartbeat_t h = hb(6); h.SubmessageHeader.submessageId = 0x55;   // not HEARTBEAT
        CDRMessage_t m; m.msg_endian = oe ? LITTLEEND : BIGEND;
        C::addOctet(&m, 0x99);
        CHECK(C::createSubmessageHeartbeat(&m, &h));
        B want = {0x99, 0x55, 6};
        if (oe) { want.push_back(28); want.push_back(0); } else { want.push_back(0); want.push_back(28); }
        want.insert(want.end(), kBody.begin(), kBody.end());
        CHECK(m.buffer == want);
        CHECK(m.buffer.size() == 1 + 32 && m.length == m.w_pos && m.w_pos == m.buffer.size());
    }

    // Sentence 5. createMessageHeartbeat writes a default RTPS header (protocol version, vendor
    // unknown) carrying the given GUID prefix, builds the submessage in a fresh (big-endian)
    // temporary, appends it and sets the length to the position.
    // → createMessage_ok, createMessage_bytes, createMessage_shape, createMessage_guid,
    //   createMessage_record
    for (int bits = 0; bits < 8; ++bits) {
        GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = octet(i * 7);
        SubmsgHeartbeat_t h = hb(bits);
        CDRMessage_t m; m.msg_endian = LITTLEEND;
        CHECK(C::createMessageHeartbeat(&m, g, &h));
        B want = {'R', 'T', 'P', 'S', PROTOCOLVERSION.major, PROTOCOLVERSION.minor, 0, 0};
        want.insert(want.end(), g.value.begin(), g.value.end());
        want.insert(want.end(), {HEARTBEAT, octet(bits), 0, 28});
        want.insert(want.end(), kBody.begin(), kBody.end());
        CHECK(m.buffer == want);
        CHECK(m.buffer.size() == 52 && m.length == 52);
        CHECK(B(m.buffer.begin() + 8, m.buffer.begin() + 20) == B(g.value.begin(), g.value.end()));
        CHECK(h.SubmessageHeader.flagsOctet() == bits);
    }
    DONE();
}


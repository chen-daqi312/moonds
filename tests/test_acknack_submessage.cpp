// One check per AckNackSubmessageSerialization theory statement.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
using C = CDRMessageCreator;
static B bytes(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }

static SubmsgAcknack_t sample(bool oldFlag0, bool endianness, bool fin, size_t words) {
    SubmsgAcknack_t a;
    a.SubmessageHeader.flags[0] = oldFlag0;
    for (int i = 2; i < 8; ++i) a.SubmessageHeader.flags[i] = true;  // must be cleared
    a.endiannessFlag = endianness; a.finalFlag = fin;
    a.readerId = EntityId_t(0, 0, 1, 0x04); a.writerId = EntityId_t(0, 0, 1, 0x03);
    a.readerSNState.base = {0, 7}; a.readerSNState.numBits = 32 * static_cast<uint32_t>(words);
    for (size_t i = 0; i < words; ++i) a.readerSNState.bitmap.push_back(0x01020304u + static_cast<uint32_t>(i));
    a.count = 0x0A0B0C0D;
    return a;
}

int main() {
    for (size_t w = 0; w <= 3; ++w) {
        // old flag 0 set → BIGEND body, regardless of endiannessFlag
        SubmsgAcknack_t a = sample(true, false, true, w);
        CDRMessage_t m; m.msg_endian = LITTLEEND;
        CHECK(C::createSubmessageAcknack(&m, &a));
        B out = bytes(m);
        const size_t body = 24 + 4 * w;
        CHECK(out.size() == 4 + body);                                  // header then body, length 24+4w
        CHECK(out[0] == ACKNACK);                                       // kind unchanged
        CHECK(out[1] == 0x02);                                          // flag0=false, flag1=true, 2..7 clear
        CHECK(out[2] == (body & 0xFF) && out[3] == (body >> 8));        // length in new flag-0 order (little)
        CHECK((B(out.begin() + 4, out.begin() + 12) == B{0, 0, 1, 4, 0, 0, 1, 3}));  // readerId, writerId
        CHECK((B(out.begin() + 12, out.begin() + 20) == B{0, 0, 0, 0, 0, 0, 0, 7}));  // SN base, big-endian
        CHECK((B(out.end() - 4, out.end()) == B{0x0A, 0x0B, 0x0C, 0x0D}));            // count last, big
        CHECK(a.SubmessageHeader.flags[0] == false && a.SubmessageHeader.flags[1] == true);
        for (int i = 2; i < 8; ++i) CHECK(!a.SubmessageHeader.flags[i]);
        CHECK(a.SubmessageHeader.submessageId == ACKNACK);
        CHECK(m.msg_endian == LITTLEEND);

        // superseded by AckNackSubmessage (unit u63167d19aa): the old flags octet does not
        // change the body, which stays in the fresh temporary's initial (big) byte order
        SubmsgAcknack_t b = sample(false, true, false, w);
        CDRMessage_t n;
        C::createSubmessageAcknack(&n, &b);
        B o2 = bytes(n);
        CHECK(o2[1] == 0x01);
        CHECK(o2[2] == 0 && o2[3] == body);                               // length big (new flag 0 set)
        CHECK((B(o2.end() - 4, o2.end()) == B{0x0A, 0x0B, 0x0C, 0x0D}));  // count big
        // the second call on the updated record follows endiannessFlag (set → BIGEND)
        CDRMessage_t n2; C::createSubmessageAcknack(&n2, &b);
        B o3 = bytes(n2); CHECK((B(o3.end() - 4, o3.end()) == B{0x0A, 0x0B, 0x0C, 0x0D}));
    }
    // createMessageAcknack: RTPS header with the prefix, then the submessage; true
    {
        GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = static_cast<octet>(i + 1);
        SubmsgAcknack_t a = sample(true, true, false, 1), a2 = a;
        CDRMessage_t m;
        CHECK(C::createMessageAcknack(&m, gp, &a));
        B out = bytes(m);
        CHECK((B(out.begin(), out.begin() + 4) == B{'R', 'T', 'P', 'S'}));
        CHECK((B(out.begin() + 8, out.begin() + 20) == B(gp.value.begin(), gp.value.end())));
        CDRMessage_t sub; C::createSubmessageAcknack(&sub, &a2);
        CHECK((B(out.begin() + 20, out.end()) == bytes(sub)));
        CHECK(out.size() == 20 + 4 + 28);
    }
    DONE();
}

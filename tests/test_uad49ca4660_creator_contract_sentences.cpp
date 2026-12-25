// Unit uad49ca4660 — RtpsMessageCreatorContract.lean (15 theorems): kind-generic message composition.
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <functional>
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

struct KindCase {
    octet id;
    std::function<void(CDRMessage_t*)> sub;                        // createSubmessageX
    std::function<bool(CDRMessage_t*, const GuidPrefix_t&)> msg;   // createMessageX
};

static SubmsgData_t dataS() { SubmsgData_t d; d.readerId = EntityId_t(1, 1, 1, 1); d.writerSN.low = 3;
    d.serializedPayload = {0, 1, 0, 0, 9, 9, 9, 9}; d.dataFlag = true; return d; }
static SubmsgHeartbeat_t hbS() { SubmsgHeartbeat_t h; h.firstSN.low = 1; h.lastSN.low = 4; h.count = 2; return h; }
static SubmsgAcknack_t anS() { SubmsgAcknack_t a; a.readerSNState.base.low = 1; a.readerSNState.numBits = 32;
    a.readerSNState.bitmap = {0x80000000u}; a.count = 1; return a; }
static SubmsgGap_t gapS() { SubmsgGap_t g; g.gapStart.low = 2; g.gapList.base.low = 5; return g; }

int main() {
    GuidPrefix_t pfx; for (int i = 0; i < 12; ++i) pfx.value[i] = static_cast<octet>(0x70 + i);
    const B P(pfx.value.begin(), pfx.value.end());
    B rtps{82, 84, 80, 83, 2, 1, 0, 0}; rtps.insert(rtps.end(), P.begin(), P.end());
    // addData_fit / addData_nofit: appends are bounded by the capacity, all or nothing.
    { CDRMessage_t m; C::initCDRMsg(&m, 3); octet d[3] = {1, 2, 3};
      CHECK(C::addData(&m, d, 2) && (m.buffer == B{1, 2}));
      CHECK(!C::addData(&m, d, 2) && (m.buffer == B{1, 2})); }
    // rtpsHeader_length / rtpsHeader_carries_prefix.
    { Header_t h; h.guidPrefix = pfx; CDRMessage_t m; C::createHeader(&m, &h);
      CHECK(m.w_pos == RTPSMESSAGE_HEADER_SIZE && (B(m.buffer.begin() + 8, m.buffer.end()) == P)); }
    // submsgHeader_length / submsgHeader_id_flags / submsgHeader_bytes / be16_roundtrip.
    for (uint32_t size : {0u, 1u, 255u, 256u, 0x1234u, 65535u}) {
        SubmessageHeader_t sh; sh.submessageId = 0x07; sh.flags[1] = true;
        CDRMessage_t m; CHECK(C::createSubmessageHeader(&m, &sh, static_cast<uint16_t>(size)));
        CHECK(m.w_pos == RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
        CHECK(m.buffer[0] == 0x07 && m.buffer[1] == 0x02);
        CHECK(m.buffer[2] == octet(size / 256 % 256) && m.buffer[3] == octet(size % 256));
        CHECK(m.buffer[2] * 256u + m.buffer[3] == size);
    }
    const KindCase kinds[4] = {
        {0x15, [](CDRMessage_t* m) { auto s = dataS(); C::createSubmessageData(m, &s); },
               [](CDRMessage_t* m, const GuidPrefix_t& p) { auto s = dataS(); return C::createMessageData(m, p, &s); }},
        {0x07, [](CDRMessage_t* m) { auto s = hbS(); C::createSubmessageHeartbeat(m, &s); },
               [](CDRMessage_t* m, const GuidPrefix_t& p) { auto s = hbS(); return C::createMessageHeartbeat(m, p, &s); }},
        {0x06, [](CDRMessage_t* m) { auto s = anS(); C::createSubmessageAcknack(m, &s); },
               [](CDRMessage_t* m, const GuidPrefix_t& p) { auto s = anS(); return C::createMessageAcknack(m, p, &s); }},
        {0x08, [](CDRMessage_t* m) { auto s = gapS(); C::createSubmessageGap(m, &s); },
               [](CDRMessage_t* m, const GuidPrefix_t& p) { auto s = gapS(); return C::createMessageGap(m, p, &s); }},
    };
    for (const KindCase& k : kinds) {
        CDRMessage_t sub; k.sub(&sub);
        const size_t bodyLen = sub.w_pos - 4u;
        const B body(sub.buffer.begin() + 4, sub.buffer.end());
        // kind_ids: the submessage carries the kind's RTPS id.
        CHECK(sub.buffer[0] == k.id);
        // createSubmessage_full: header (4 octets) then body.
        CHECK(sub.w_pos == 4 + bodyLen);
        // createSubmessage_length_field: the length field is the body length.
        CHECK(sub.buffer[2] * 256u + sub.buffer[3] == bodyLen);
        CDRMessage_t m; CHECK(k.msg(&m, pfx));
        // createMessage_full: header ++ submessage header ++ body.
        B want = rtps; want.insert(want.end(), sub.buffer.begin(), sub.buffer.end());
        CHECK(m.buffer == want);
        // createMessage_length: 24 + body length.
        CHECK(m.w_pos == 24 + bodyLen);
        // createMessage_body_offset: the body sits at offset 24 for every kind.
        CHECK((B(m.buffer.begin() + 24, m.buffer.end()) == body));
        // createMessage_starts_with_header: whatever the capacity, the message begins with the header.
        for (uint32_t cap : {20u, 24u, 30u}) {
            CDRMessage_t t; C::initCDRMsg(&t, cap); k.msg(&t, pfx);
            CHECK(t.w_pos >= 20 && (B(t.buffer.begin(), t.buffer.begin() + 20) == rtps));
        }
    }
    // kind_ids: 0x15, 0x07, 0x06, 0x08 and pairwise distinct.
    CHECK(DATA == 0x15 && HEARTBEAT == 0x07 && ACKNACK == 0x06 && GAP == 0x08);
    for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) CHECK((kinds[a].id == kinds[b].id) == (a == b));
    DONE();
}

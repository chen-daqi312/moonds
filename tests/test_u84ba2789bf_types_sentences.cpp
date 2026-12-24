// Unit u84ba2789bf — RtpsMessageTypes, one check per sentence of the theory.
#include <type_traits>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;

int main() {
    // Header_t(): version = PROTOCOLVERSION, vendor = VENDORID_UNKNOWN (0,0), GUID prefix keeps its default.
    Header_t h;
    CHECK(h.version.major == PROTOCOLVERSION.major && h.version.minor == PROTOCOLVERSION.minor);
    CHECK(h.vendorId.v[0] == 0 && h.vendorId.v[1] == 0);
    CHECK(h.guidPrefix == GuidPrefix_t{});
    // A header is determined by its fields.
    Header_t h2; CHECK(h == h2);
    h2.guidPrefix.value[11] = 7; CHECK(h != h2);
    h2.guidPrefix = h.guidPrefix; h2.vendorId.v[0] = 1; CHECK(h != h2);

    // SubmessageKind codes.
    CHECK(PAD == 0x01 && ACKNACK == 0x06 && HEARTBEAT == 0x07 && GAP == 0x08 && INFO_TS == 0x09);
    CHECK(INFO_SRC == 0x0c && INFO_REPLY_IP4 == 0x0d && INFO_DST == 0x0e && INFO_REPLY == 0x0f);
    CHECK(NACK_FRAG == 0x12 && HEARTBEAT_FRAG == 0x13 && DATA == 0x15 && DATA_FRAG == 0x16);
    CHECK(submessageCodesDistinct());
    // Decoding inverts encoding; 0x00 and 0x02 are not kinds.
    for (SubmessageKind k : kAllSubmessageKinds) { SubmessageKind d = PAD; CHECK(submessageKindFromCode(k, &d) && d == k); }
    { SubmessageKind d = DATA; CHECK(!submessageKindFromCode(0x00, &d) && d == DATA); CHECK(!submessageKindFromCode(0x02, &d)); }
    { int n = 0; for (int c = 0; c < 256; ++c) n += submessageKindFromCode(static_cast<octet>(c), nullptr); CHECK(n == 13); }

    // SubmessageHeader_t = (kind, 16-bit length, flags octet).
    static_assert(std::is_same<decltype(SubmessageHeader_t::submessageLength), uint16_t>::value, "16-bit length");
    { SubmessageHeader_t sh; sh.flags[0] = sh.flags[3] = true; CHECK(sh.flagsOctet() == 0x09); }

    // Flag lists: DATA 4, HEARTBEAT 3, ACKNACK 2, GAP 1, endianness first.
    SubmsgData_t d; d.endiannessFlag = false; d.keyFlag = true;
    CHECK(SubmsgData_t::kNumFlags == 4 && d.flagList()[0] == false && d.flagList()[3] == true);
    SubmsgHeartbeat_t hb; hb.livelinessFlag = true;
    CHECK(SubmsgHeartbeat_t::kNumFlags == 3 && hb.flagList()[0] == hb.endiannessFlag && hb.flagList()[2]);
    SubmsgAcknack_t an; an.finalFlag = true;
    CHECK(SubmsgAcknack_t::kNumFlags == 2 && an.flagList()[0] == an.endiannessFlag && an.flagList()[1]);
    SubmsgGap_t g; g.endiannessFlag = false;
    CHECK(SubmsgGap_t::kNumFlags == 1 && g.flagList()[0] == false);
    CHECK(d.SubmessageHeader.submessageId == DATA && hb.SubmessageHeader.submessageId == HEARTBEAT &&
          an.SubmessageHeader.submessageId == ACKNACK && g.SubmessageHeader.submessageId == GAP);

    // CDRMessage_t(): pos 0, no buffer, max_size = RTPSMESSAGE_MAX_SIZE, BIGEND.
    CDRMessage_t m;
    CHECK(m.w_pos == 0 && !m.hasBuffer() && m.max_size == RTPSMESSAGE_MAX_SIZE && m.msg_endian == BIGEND);
    // pos / max_size / length are uint16 fields, stored modulo 65536.
    static_assert(std::is_same<decltype(CDRMessage_t::w_pos), uint16_t>::value, "pos is uint16");
    static_assert(std::is_same<decltype(CDRMessage_t::max_size), uint16_t>::value, "max_size is uint16");
    static_assert(std::is_same<decltype(CDRMessage_t::length), uint16_t>::value, "length is uint16");
    CHECK(storeU16(65536) == 0 && storeU16(70000) == 4464 && storeU16(65535) == 65535);
    { CDRMessage_t big(70000); CHECK(big.max_size == 4464); }
    // The destructor frees the buffer only when non-null; release is idempotent.
    m.release(); CHECK(!m.hasBuffer());                   // no buffer: nothing happens
    CDRMessageCreator::addOctet(&m, 5); CHECK(m.hasBuffer());
    m.release(); CHECK(!m.hasBuffer()); m.release(); CHECK(!m.hasBuffer());
    DONE();
}

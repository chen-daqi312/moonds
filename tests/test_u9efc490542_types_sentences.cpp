// Unit u9efc490542 — RtpsMessageTypes sentences, one check block per sentence of the theory.
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <type_traits>
using namespace moonds::rtps;

int main() {
    // Submessage ids are macros with these octet values (pairwise distinct, one octet each).
#ifndef PAD
#error "PAD must be a macro"
#endif
    static_assert(PAD == 0x01, "PAD id"); CHECK(PAD == 0x01 && sizeof(PAD) == 1);
#ifndef DATA
#error "DATA must be a macro"
#endif
    static_assert(DATA == 0x15, "DATA id"); CHECK(DATA == 0x15 && sizeof(DATA) == 1);
    // @ids
    // Header_t(): version = PROTOCOLVERSION (2.1), vendorId = VENDORID_UNKNOWN ({0,0}); 12-octet prefix; 20 on the wire.
    { Header_t h; CHECK(h.version.major == 2 && h.version.minor == 1); CHECK(h.vendorId.v[0] == 0 && h.vendorId.v[1] == 0);
      CHECK(h.guidPrefix.value.size() == 12); CHECK(RTPSMESSAGE_HEADER_SIZE == 20); }
    // SubmessageHeader_t = id (octet), length (uint16), flags (octet); flag i lives at bit i; 4 octets.
    { static_assert(std::is_same<decltype(SubmessageHeader_t::submessageId), octet>::value, "id octet");
      static_assert(std::is_same<decltype(SubmessageHeader_t::submessageLength), uint16_t>::value, "length uint16");
      SubmessageHeader_t h; CHECK(h.flagsOctet() == 0); h.flags[0] = h.flags[3] = h.flags[7] = true;
      CHECK(h.flagsOctet() == (BIT(0) | BIT(3) | BIT(7)) && h.flagsOctet() == 0x89);
      CHECK(BIT(8) == 0 && RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4); }
    // Data carries flags E,Q,D,K at bits 0..3.
    { SubmsgData_t d; CHECK(d.SubmessageHeader.submessageId == DATA && SubmsgData_t::kNumFlags == 4);
      d.endiannessFlag = false; CHECK(d.headerFlags() == 0); d.inlineQosFlag = true; CHECK(d.headerFlags() == 0x02);
      d.endiannessFlag = d.dataFlag = d.keyFlag = true; CHECK(d.headerFlags() == 0x0F && d.headerFlags() < (1 << SubmsgData_t::kNumFlags)); }
    // Heartbeat carries flags E,F,L at bits 0..2.
    { SubmsgHeartbeat_t h; CHECK(h.SubmessageHeader.submessageId == HEARTBEAT && SubmsgHeartbeat_t::kNumFlags == 3);
      h.endiannessFlag = false; h.livelinessFlag = true; CHECK(h.headerFlags() == 0x04);
      h.endiannessFlag = h.finalFlag = true; CHECK(h.headerFlags() == 0x07 && h.headerFlags() < (1 << SubmsgHeartbeat_t::kNumFlags)); }
    // AckNack carries flags E,F at bits 0..1.
    { SubmsgAcknack_t a; CHECK(a.SubmessageHeader.submessageId == ACKNACK && SubmsgAcknack_t::kNumFlags == 2);
      CHECK(a.headerFlags() == 0x01); a.finalFlag = true; CHECK(a.headerFlags() == 0x03);
      a.endiannessFlag = false; CHECK(a.headerFlags() == 0x02 && a.headerFlags() < (1 << SubmsgAcknack_t::kNumFlags)); }
    // Gap carries only flag E at bit 0.
    { SubmsgGap_t g; CHECK(g.SubmessageHeader.submessageId == GAP && SubmsgGap_t::kNumFlags == 1);
      CHECK(g.headerFlags() == 0x01); g.endiannessFlag = false; CHECK(g.headerFlags() == 0); }
    // InfoTS = header + timestamp (seconds, fraction); no boolean flags.
    { SubmsgInfoTS_t i; CHECK(i.SubmessageHeader.submessageId == INFO_TS && i.SubmessageHeader.submessageId == 0x09);
      CHECK(i.timestamp.seconds == 0 && i.timestamp.fraction == 0 && SubmsgInfoTS_t::kNumFlags == 0);
      static_assert(std::is_same<decltype(Time_t::seconds), int32_t>::value, "seconds int32");
      static_assert(std::is_same<decltype(Time_t::fraction), uint32_t>::value, "fraction uint32"); }
    // CDRMessage_t(): pos 0, no buffer, max_size RTPSMESSAGE_MAX_SIZE (2048), BIGEND; 2048 fits the uint16 fields.
    { CDRMessage_t m; CHECK(m.w_pos == 0 && !m.hasBuffer() && m.max_size == 2048 && RTPSMESSAGE_MAX_SIZE == 2048);
      CHECK(m.msg_endian == BIGEND); static_assert(RTPSMESSAGE_MAX_SIZE < 65536, "fits uint16"); }
    // ~CDRMessage_t() frees the buffer only if there is one (once; never for a null buffer).
    { CDRMessage_t m; CHECK(m.dtorFrees() == 0); m.release(); CHECK(m.dtorFrees() == 0);
      CDRMessage_t a(16); CHECK(a.dtorFrees() == 1); a.release(); CHECK(a.dtorFrees() == 0 && !a.hasBuffer()); }
    // @next
    DONE();
}

// Unit u2ce3915a26 — one block per port-mapped reference definition (.einsteinOS/port/u2ce3915a26.tsv),
// checking the behaviour the theory states for it (RtpsMessageTypes, CdrMessageBuffer, RtpsHeaderEncoding,
// RtpsMessageCreatorContract, RtpsMessageReceiver).
#include <cstring>
#include <type_traits>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

int main() {
    // CDRMessage (CDRMessage.h): bounded appends in msg_endian, cursor readers that fail without moving.
    { CDRMessage_t m; m.msg_endian = BIGEND; CHECK(CDRMessage::initCDRMsg(&m, 8));
      CHECK(m.w_pos == 0 && m.max_size == 8 && m.msg_endian == BIGEND);
      CHECK(CDRMessage::addUInt32(&m, 0x01020304u));
      CHECK((B(m.buffer.begin(), m.buffer.end()) == B{1, 2, 3, 4}));
      octet five[5] = {}; CHECK(!CDRMessage::addData(&m, five, 5)); CHECK(m.w_pos == 4);
      m.w_pos = 0; uint32_t v = 0; CHECK(CDRMessage::readUInt32(&m, &v) && v == 0x01020304u && m.w_pos == 4);
      CHECK(!CDRMessage::readUInt32(&m, &v) && m.w_pos == 4); }

    // MessageReceiver (MessageReceiver.h): reset state, short messages refused, header becomes source state.
    { MessageReceiver r;
      CHECK(r.getSourceVersion() == PROTOCOLVERSION && r.getDestVersion() == PROTOCOLVERSION);
      CHECK(r.getSourceVendorId() == VENDORID_UNKNOWN && r.getSourceGuidPrefix() == GuidPrefix_t());
      CHECK(!r.getHaveTimestamp());
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList().size() == 1);
      Header_t h; h.vendorId.v = {{0x01, 0x0F}}; for (int i = 0; i < 12; ++i) h.guidPrefix.value[size_t(i)] = octet(0x30 + i);
      CDRMessage_t m; C::createHeader(&m, &h);
      GuidPrefix_t me; me.value.fill(0x77); octet addr[16] = {}; addr[15] = 9;
      CHECK(!r.processMsg(me, addr, m.buffer.data(), short(19)) && r.lastError() == ReceiverError::TooShort);
      CHECK(r.processMsg(me, addr, m.buffer.data(), short(m.buffer.size())));
      CHECK(r.getSourceGuidPrefix() == h.guidPrefix && r.getSourceVendorId() == h.vendorId);
      CHECK(r.getDestGuidPrefix() == me && r.getUnicastReplyLocatorList()[0].address[15] == 9); }

    // ACKNACK (rtps_messages.h): submessage id 0x06; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(ACKNACK == 0x06); CHECK(int(ACKNACK) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(ACKNACK, &k) && k == ACKNACK);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = ACKNACK;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x06);
      CHECK(SubmsgAcknack_t().SubmessageHeader.submessageId == ACKNACK); }

    // CDRMessage_t (rtps_messages.h): ctor gives pos 0, no buffer, max_size 2048 (fits uint16), BIGEND;
    // the destructor frees only an existing buffer, exactly once.
    { CDRMessage_t m; CHECK(m.w_pos == 0 && !m.hasBuffer());
      CHECK(m.max_size == 2048 && RTPSMESSAGE_MAX_SIZE == 2048 && RTPSMESSAGE_MAX_SIZE < 65536u);
      CHECK(m.msg_endian == BIGEND);
      CHECK(m.dtorFrees() == 0); m.release(); CHECK(m.dtorFrees() == 0);
      C::initCDRMsg(&m, 8); octet o = 1; C::addData(&m, &o, 1);
      CHECK(m.hasBuffer() && m.dtorFrees() == 1); m.release(); CHECK(m.dtorFrees() == 0); }

    // DATA (rtps_messages.h): submessage id 0x15; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(DATA == 0x15); CHECK(int(DATA) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(DATA, &k) && k == DATA);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = DATA;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x15);
      CHECK(SubmsgData_t().SubmessageHeader.submessageId == DATA); }

    // DATA_FRAG (rtps_messages.h): submessage id 0x16; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(DATA_FRAG == 0x16); CHECK(int(DATA_FRAG) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(DATA_FRAG, &k) && k == DATA_FRAG);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = DATA_FRAG;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x16); }

    // GAP (rtps_messages.h): submessage id 0x08; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(GAP == 0x08); CHECK(int(GAP) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(GAP, &k) && k == GAP);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = GAP;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x08);
      CHECK(SubmsgGap_t().SubmessageHeader.submessageId == GAP); }

    // HEARTBEAT (rtps_messages.h): submessage id 0x07; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(HEARTBEAT == 0x07); CHECK(int(HEARTBEAT) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(HEARTBEAT, &k) && k == HEARTBEAT);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = HEARTBEAT;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x07);
      CHECK(SubmsgHeartbeat_t().SubmessageHeader.submessageId == HEARTBEAT); }

    // HEARTBEAT_FRAG (rtps_messages.h): submessage id 0x13; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(HEARTBEAT_FRAG == 0x13); CHECK(int(HEARTBEAT_FRAG) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(HEARTBEAT_FRAG, &k) && k == HEARTBEAT_FRAG);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = HEARTBEAT_FRAG;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x13); }

    // Header_t (rtps_messages.h): defaults to version 2.1 and VENDORID_UNKNOWN {0,0}; 12-octet prefix;
    // magic(4) + version(2) + vendor(2) + prefix(12) = 20 octets on the wire.
    { Header_t h; CHECK(h.version.major == 2 && h.version.minor == 1);
      CHECK(h.vendorId.v[0] == 0 && h.vendorId.v[1] == 0);
      CHECK(h.guidPrefix.value.size() == 12);
      CHECK(4 + 2 + 2 + 12 == RTPSMESSAGE_HEADER_SIZE);
      CDRMessage_t m; C::createHeader(&m, &h); CHECK(m.buffer.size() == 20); }

    // INFO_DST (rtps_messages.h): submessage id 0x0e; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(INFO_DST == 0x0e); CHECK(int(INFO_DST) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(INFO_DST, &k) && k == INFO_DST);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = INFO_DST;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x0e); }

    // INFO_REPLY (rtps_messages.h): submessage id 0x0f; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(INFO_REPLY == 0x0f); CHECK(int(INFO_REPLY) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(INFO_REPLY, &k) && k == INFO_REPLY);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = INFO_REPLY;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x0f); }

    // INFO_REPLY_IP4 (rtps_messages.h): submessage id 0x0d; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(INFO_REPLY_IP4 == 0x0d); CHECK(int(INFO_REPLY_IP4) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(INFO_REPLY_IP4, &k) && k == INFO_REPLY_IP4);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = INFO_REPLY_IP4;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x0d); }

    // INFO_SRC (rtps_messages.h): submessage id 0x0c; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(INFO_SRC == 0x0c); CHECK(int(INFO_SRC) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(INFO_SRC, &k) && k == INFO_SRC);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = INFO_SRC;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x0c); }

    // INFO_TS (rtps_messages.h): submessage id 0x09; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(INFO_TS == 0x09); CHECK(int(INFO_TS) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(INFO_TS, &k) && k == INFO_TS);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = INFO_TS;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x09);
      CHECK(SubmsgInfoTS_t().SubmessageHeader.submessageId == INFO_TS); }

    // NACK_FRAG (rtps_messages.h): submessage id 0x12; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(NACK_FRAG == 0x12); CHECK(int(NACK_FRAG) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(NACK_FRAG, &k) && k == NACK_FRAG);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = NACK_FRAG;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x12); }

    // PAD (rtps_messages.h): submessage id 0x01; one octet; decodes back to itself;
    // written as octet 0 of a submessage header.
    { CHECK(PAD == 0x01); CHECK(int(PAD) < 256);
      SubmessageKind k = SUBMSG_PAD; CHECK(submessageKindFromCode(PAD, &k) && k == PAD);
      CDRMessage_t m; C::initCDRMsg(&m, 4); SubmessageHeader_t sh; sh.submessageId = PAD;
      CHECK(C::createSubmessageHeader(&m, &sh, 0) && m.buffer[0] == 0x01);
      // the thirteen ids are pairwise distinct; ids outside the table (0x00, 0x02) decode to nothing.
      for (int i = 0; i < 13; ++i) for (int j = 0; j < 13; ++j)
          CHECK((i == j) == (kAllSubmessageKinds[i] == kAllSubmessageKinds[j]));
      SubmessageKind u = SUBMSG_DATA; CHECK(!submessageKindFromCode(0x00, &u) && !submessageKindFromCode(0x02, &u));
      CHECK(u == SUBMSG_DATA); }

    // SubmessageHeader_t (rtps_messages.h): id(1) + flags(1) + length(2) = 4 octets; flag i is BIT(i).
    { CHECK(1 + 1 + 2 == RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
      CHECK(BIT(0) == 1 && BIT(1) == 2 && BIT(2) == 4 && BIT(3) == 8 && BIT(7) == 128 && BIT(8) == 0);
      for (int i = 0; i < 16; ++i) CHECK(int(BIT(i)) < 256);
      SubmessageHeader_t sh; CHECK(sh.flagsOctet() == 0);
      for (int i = 0; i < 8; ++i) sh.flags[i] = true; CHECK(sh.flagsOctet() == 0xFF);
      SubmessageHeader_t s2; s2.flags[0] = s2.flags[3] = true; CHECK(s2.flagsOctet() == 0x09); }

    // SubmsgAcknack_t (rtps_messages.h): flags E,F at bits 0,1.
    { SubmsgAcknack_t a; CHECK(SubmsgAcknack_t::kNumFlags == 2 && (1 << SubmsgAcknack_t::kNumFlags) <= 256);
      a.endiannessFlag = true; a.finalFlag = true; CHECK(a.headerFlags() == 0x03);
      a.endiannessFlag = false; CHECK(a.headerFlags() == 0x02); }

    // SubmsgData_t (rtps_messages.h): flags E,Q,D,K at bits 0..3.
    { SubmsgData_t d; CHECK(SubmsgData_t::kNumFlags == 4 && (1 << SubmsgData_t::kNumFlags) <= 256);
      d.endiannessFlag = d.inlineQosFlag = d.dataFlag = d.keyFlag = true; CHECK(d.headerFlags() == 0x0F);
      d.inlineQosFlag = false; CHECK(d.headerFlags() == 0x0D); }

    // SubmsgGap_t (rtps_messages.h): only the E flag, bit 0.
    { SubmsgGap_t g; CHECK(SubmsgGap_t::kNumFlags == 1 && (1 << SubmsgGap_t::kNumFlags) <= 256);
      g.endiannessFlag = true; CHECK(g.headerFlags() == 0x01);
      g.endiannessFlag = false; CHECK(g.headerFlags() == 0x00); }

    // SubmsgHeartbeat_t (rtps_messages.h): flags E,F,L at bits 0..2.
    { SubmsgHeartbeat_t hb; CHECK(SubmsgHeartbeat_t::kNumFlags == 3 && (1 << SubmsgHeartbeat_t::kNumFlags) <= 256);
      hb.endiannessFlag = hb.finalFlag = hb.livelinessFlag = true; CHECK(hb.headerFlags() == 0x07);
      hb.finalFlag = false; CHECK(hb.headerFlags() == 0x05); }

    // SubmsgInfoTS_t (rtps_messages.h): header + timestamp, no boolean flag fields.
    { SubmsgInfoTS_t ts; CHECK(SubmsgInfoTS_t::kNumFlags == 0);
      CHECK(ts.SubmessageHeader.submessageId == INFO_TS);
      CHECK(ts.timestamp.seconds == 0 && ts.timestamp.fraction == 0u); }

    // CDRMessageCreator::CDRMessageCreator: constructing a creator sets up no state; every operation
    // gives the same bytes with or without an instance.
    { C c; (void)c; CDRMessage_t a, b; C::initCDRMsg(&a, 4); C::initCDRMsg(&b, 4);
      CHECK(C::addUshort(&a, 0x0102)); C* p = new C(); CHECK(p->addUshort(&b, 0x0102));
      CHECK(a.buffer == b.buffer); delete p; }

    // CDRMessageCreator::createHeader: 'R','T','P','S', major, minor, vendor[0..1], 12 prefix octets;
    // capacity 20 and exactly full afterwards; returns true.
    { Header_t h; h.version.major = 2; h.version.minor = 1; h.vendorId.v = {{0x01, 0x0F}};
      for (int i = 0; i < 12; ++i) h.guidPrefix.value[size_t(i)] = octet(i + 1);
      CDRMessage_t m; C::initCDRMsg(&m, 100); octet junk[3] = {9, 9, 9}; C::addData(&m, junk, 3);
      CHECK(C::createHeader(&m, &h));
      CHECK((B(m.buffer.begin(), m.buffer.end()) == B{'R','T','P','S',2,1,0x01,0x0F,1,2,3,4,5,6,7,8,9,10,11,12}));
      CHECK(m.w_pos == 20 && m.length == 20 && m.max_size == 20);
      CHECK(!C::addData(&m, junk, 1)); }

    // CDRMessageCreator::createSubmessageHeader: id, flags octet, 16-bit length in msg_endian; refused without 4 octets of room.
    { SubmessageHeader_t sh; sh.submessageId = HEARTBEAT; sh.flags[0] = sh.flags[1] = true;
      CDRMessage_t be; be.msg_endian = BIGEND; C::initCDRMsg(&be, 4);
      CHECK(C::createSubmessageHeader(&be, &sh, 0x011C));
      CHECK((B(be.buffer.begin(), be.buffer.end()) == B{0x07, 0x03, 0x01, 0x1C}));
      CDRMessage_t le; le.msg_endian = LITTLEEND; C::initCDRMsg(&le, 4);
      CHECK(C::createSubmessageHeader(&le, &sh, 0x011C));
      CHECK((B(le.buffer.begin(), le.buffer.end()) == B{0x07, 0x03, 0x1C, 0x01}));
      CDRMessage_t tight; C::initCDRMsg(&tight, 3);
      CHECK(!C::createSubmessageHeader(&tight, &sh, 1) && tight.w_pos == 0); }

    // CDRMessageCreator::~CDRMessageCreator: virtual, releases nothing; messages written through a
    // destroyed creator keep their bytes.
    { CDRMessage_t m; C::initCDRMsg(&m, 2);
      { C* p = new C(); p->addOctet(&m, 0xAB); delete p; }
      CHECK(m.w_pos == 1 && m.buffer[0] == 0xAB);
      CHECK(std::has_virtual_destructor<C>::value); }

    // DEFAULT_ENDIAN: the host byte order.
    { const uint16_t probe = 0x0102; octet first; std::memcpy(&first, &probe, 1);
      CHECK(DEFAULT_ENDIAN == (first == 0x01 ? BIGEND : LITTLEEND));
      CDRMessage_t m; m.msg_endian = DEFAULT_ENDIAN; CDRMessage::initCDRMsg(&m, 2);
      CHECK(CDRMessage::addUInt16(&m, probe)); octet native[2]; std::memcpy(native, &probe, 2);
      CHECK(m.buffer[0] == native[0] && m.buffer[1] == native[1]); }

    DONE();
}

// Unit u9281ff1ed4 — RtpsMessageWireFormat: one check block per "Source semantics" sentence.
#include <string>
#include <vector>
#include "u9281ff1ed4_check.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using R = CDRMessage;

int main() {
    // S1: a fresh message is empty, positioned at 0, big-endian; has a max size.
    { CDRMessage_t m; CHECK(m.w_pos == 0 && m.length == 0 && m.msg_endian == BIGEND && m.max_size > 0 && m.buffer.empty()); }
    // S2: add* fails leaving nothing changed when over max size.
    { CDRMessage_t m; C::initCDRMsg(&m, 6); CHECK(C::addUInt32(&m, 1)); CHECK(!C::addUInt32(&m, 2)); CHECK(m.w_pos == 4);
      CHECK(C::addUInt16(&m, 3)); CHECK(!C::addOctet(&m, 9)); CHECK(m.w_pos == 6); }
    // S3: read* advances by exactly the bytes taken, fails when fewer remain.
    { CDRMessage_t m; C::initCDRMsg(&m, 20); C::addUInt32(&m, 0x01020304); C::addUInt16(&m, 0x0506);
      uint32_t a = 0; uint16_t b = 0; octet o = 0; CHECK(R::setPos(&m, 0));
      CHECK(R::readUInt32(&m, &a)); CHECK(a == 0x01020304); CHECK(R::readUInt16(&m, &b)); CHECK(b == 0x0506);
      CHECK(!R::readOctet(&m, &o)); }
    // S4: little-endian integer is the reverse of its big-endian encoding.
    { CDRMessage_t be, le; C::initCDRMsg(&be, 8); C::initCDRMsg(&le, 8);
      uint32_t v = 0x01020304; C::addData(&be, reinterpret_cast<octet*>(&v), 0);
      octet raw[4] = {1, 2, 3, 4}; C::addData(&be, raw, 4); C::addDataReversed(&le, raw, 4);
      CHECK(le.buffer[0] == 4 && le.buffer[3] == 1 && be.buffer[0] == 1 && be.buffer[3] == 4); }
    // S5: submessage ids are the RTPS 2.x constants, pairwise distinct, one octet each.
    { CHECK(PAD == 0x01 && ACKNACK == 0x06 && HEARTBEAT == 0x07 && GAP == 0x08 && INFO_TS == 0x09);
      CHECK(INFO_SRC == 0x0c && INFO_REPLY_IP4 == 0x0d && INFO_DST == 0x0e && INFO_REPLY == 0x0f);
      CHECK(NACK_FRAG == 0x12 && HEARTBEAT_FRAG == 0x13 && DATA == 0x15 && DATA_FRAG == 0x16);
      for (int i = 0; i < 13; ++i) { CHECK(static_cast<int>(kAllSubmessageKinds[i]) < 256);
          for (int j = i + 1; j < 13; ++j) CHECK(kAllSubmessageKinds[i] != kAllSubmessageKinds[j]); } }
    // S6: RTPS header is 20 bytes, default carries unknown vendor 0.0 and version 2.x.
    { Header_t h; CHECK(h.vendorId.v[0] == 0 && h.vendorId.v[1] == 0); CHECK(h.version.major == 2);
      h.guidPrefix = u9281::prefix(); CDRMessage_t m; C::initCDRMsg(&m, 64); C::createHeader(&m, &h); CHECK(m.w_pos == 20); }
    // S7: submessage header is 4 bytes; flag bit 0 is the endianness flag.
    { SubmessageHeader_t sh; sh.submessageId = DATA; sh.flags[0] = true; CDRMessage_t m; C::initCDRMsg(&m, 8);
      C::createSubmessageHeader(&m, &sh, 5); CHECK(m.w_pos == 4); CHECK(m.buffer[1] & 1); }
    // S8: a sequence number is a signed high word and an unsigned low word.
    { SequenceNumber_t sn; sn.high = -2; sn.low = 0xFFFFFFFEu; CDRMessage_t m; C::initCDRMsg(&m, 8); C::addSequenceNumber(&m, &sn);
      CHECK(m.w_pos == 8); SequenceNumber_t r; CHECK(R::setPos(&m, 0)); CHECK(R::readSequenceNumber(&m, &r)); CHECK(r.high == -2 && r.low == 0xFFFFFFFEu); CHECK(m.w_pos == 8); }
    // S9: moonds' copy copies the bytes too.
    { CDRMessage_t a; C::initCDRMsg(&a, 16); C::addUInt32(&a, 0xAABBCCDDu); CDRMessage_t b(a);
      CHECK(b.buffer == a.buffer && b.w_pos == a.w_pos && b.max_size == a.max_size && b.msg_endian == a.msg_endian); }
    U9281_DONE();
}

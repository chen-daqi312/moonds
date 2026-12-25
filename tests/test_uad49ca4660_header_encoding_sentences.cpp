// Unit uad49ca4660 — RtpsHeaderEncoding.lean (13 theorems): createHeader, createSubmessageHeader, byte order.
#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

static Header_t hdr(octet maj, octet min, octet v0, octet v1, octet seed) {
    Header_t h; h.version.major = maj; h.version.minor = min; h.vendorId.v = {{v0, v1}};
    for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = static_cast<octet>(seed + i);
    return h;
}
static B pfx(const Header_t& h) { return B(h.guidPrefix.value.begin(), h.guidPrefix.value.end()); }

int main() {
    // addOctets_fit: octet-by-octet writes that fit land in order after what is there.
    { CDRMessage_t m; C::initCDRMsg(&m, 6); C::addOctet(&m, 9);
      for (octet o : {1, 2, 3, 4, 5}) C::addOctet(&m, o);
      CHECK((m.buffer == B{9, 1, 2, 3, 4, 5})); }
    const Header_t H = hdr(7, 3, 0x01, 0x0F, 0x40);
    CDRMessage_t m; C::addOctet(&m, 0xEE);  // createHeader re-initialises: earlier contents go
    CHECK(C::createHeader(&m, &H));
    // createHeader_bytes: magic, version, vendor, prefix in order.
    { B want{82, 84, 80, 83, 7, 3, 0x01, 0x0F}; B p = pfx(H); want.insert(want.end(), p.begin(), p.end());
      CHECK(m.buffer == want); }
    // createHeader_length: 20 octets and msg->length = pos = 20; capacity RTPSMESSAGE_HEADER_SIZE.
    CHECK(m.w_pos == 20 && m.length == 20 && m.max_size == RTPSMESSAGE_HEADER_SIZE);
    // createHeader_magic: "RTPS".
    CHECK((B(m.buffer.begin(), m.buffer.begin() + 4) == B{82, 84, 80, 83}));
    // magic_ascii: 'R','T','P','S' are 82, 84, 80, 83.
    static_assert('R' == 82 && 'T' == 84 && 'P' == 80 && 'S' == 83, "magic ascii");
    // createHeader_prefix: octets 8..19 are the guid prefix.
    CHECK((B(m.buffer.begin() + 8, m.buffer.end()) == pfx(H)));
    // createHeader_defaults: Header_t() gives version 2.1, vendor 0,0.
    { Header_t d; for (int i = 0; i < 12; ++i) d.guidPrefix.value[i] = static_cast<octet>(i);
      CDRMessage_t n; C::createHeader(&n, &d);
      CHECK((B(n.buffer.begin() + 4, n.buffer.begin() + 8) == B{2, 1, 0, 0})); }
    // header_buffer_full: any later non-empty append is refused.
    { octet one = 1; octet four[4] = {1, 2, 3, 4};
      CHECK(!C::addData(&m, &one, 1) && !C::addData(&m, four, 4) && m.w_pos == 20);
      CDRMessage_t sub; C::addOctet(&sub, 5); CHECK(!C::appendMsg(&m, &sub) && m.buffer.size() == 20); }
    // u16Bytes_bigend: on either host a BIGEND message gets a uint16 most-significant octet first.
    { CDRMessage_t b; b.msg_endian = BIGEND; CDRMessage::addUInt16(&b, 0x1234);
      CHECK((b.buffer == B{0x12, 0x34}));
      CDRMessage_t l; l.msg_endian = LITTLEEND; CDRMessage::addUInt16(&l, 0x1234);
      CHECK((l.buffer == B{0x34, 0x12}));
      CHECK(DEFAULT_ENDIAN == BIGEND || DEFAULT_ENDIAN == LITTLEEND); }
    // createSubmessageHeader_bytes: id, flags, size-high, size-low (fresh message is BIGEND).
    for (uint16_t size : {uint16_t(0), uint16_t(28), uint16_t(0x0102), uint16_t(0xFFFF)}) {
        SubmessageHeader_t sh; sh.submessageId = 0x15; sh.flags[0] = true; sh.flags[2] = true;
        CDRMessage_t s; CHECK(s.msg_endian == BIGEND); C::initCDRMsg(&s, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE);
        CHECK(s.msg_endian == BIGEND);  // initCDRMsg keeps the byte order
        CHECK(C::createSubmessageHeader(&s, &sh, size));
        CHECK((s.buffer == B{0x15, 0x05, octet(size >> 8), octet(size & 0xFF)}));
        // submsg_buffer_full: the 4-octet buffer is exactly full; any later append is refused.
        octet x = 0; CHECK(s.w_pos == 4 && !C::addData(&s, &x, 1) && s.w_pos == 4);
        // size_field_roundtrip: the two octets decode back to the size.
        CHECK(s.buffer[2] * 256u + s.buffer[3] == size);
    }
    // create_returns_true: no add* throws, so both functions report true.
    { Header_t d; CDRMessage_t a; CHECK(C::createHeader(&a, &d));
      SubmessageHeader_t sh; CDRMessage_t b; CHECK(C::createSubmessageHeader(&b, &sh, 4)); }
    DONE();
}

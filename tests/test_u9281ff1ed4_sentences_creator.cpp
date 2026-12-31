// Unit u9281ff1ed4 — CdrMessageCreatorImpl: one check block per "Source semantics" sentence.
#include <string>
#include <vector>
#include "u9281ff1ed4_check.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;

int main() {
    // S1: createHeader writes 'R','T','P','S', version, vendor, 12 prefix octets (20 bytes), length = pos.
    { Header_t h; h.guidPrefix = u9281::prefix(); CDRMessage_t m; C::initCDRMsg(&m, 100);
      CHECK(C::createHeader(&m, &h)); CHECK(m.w_pos == 20); CHECK(m.length == 20);
      CHECK(m.buffer[0] == 'R' && m.buffer[1] == 'T' && m.buffer[2] == 'P' && m.buffer[3] == 'S');
      CHECK(m.buffer[4] == h.version.major && m.buffer[5] == h.version.minor);
      CHECK(m.buffer[6] == h.vendorId.v[0] && m.buffer[7] == h.vendorId.v[1]);
      for (int i = 0; i < 12; ++i) CHECK(m.buffer[8 + i] == i + 1); }
    // S2: createSubmessageHeader writes id, flags, 16-bit length (4 bytes), length = pos.
    { SubmessageHeader_t sh; sh.submessageId = 0x33; sh.flags[0] = true; sh.flags[2] = true;
      CDRMessage_t m; C::initCDRMsg(&m, 100);
      CHECK(C::createSubmessageHeader(&m, &sh, 0x0102)); CHECK(m.w_pos == 4); CHECK(m.length == 4);
      CHECK(m.buffer[0] == 0x33 && m.buffer[1] == 0x05); CHECK(u9281::be16(m, 2) == 0x0102); }
    // S3: DEFAULT_ENDIAN is LITTLEEND when __LITTLE_ENDIAN__ is defined, BIGEND when __BIG_ENDIAN__, else undefined.
    CHECK(defaultEndianFor(true, false).value == LITTLEEND && defaultEndianFor(true, false).defined);
    CHECK(defaultEndianFor(false, true).value == BIGEND && defaultEndianFor(false, true).defined);
    CHECK(!defaultEndianFor(false, false).defined);
    CHECK(DEFAULT_ENDIAN == LITTLEEND || DEFAULT_ENDIAN == BIGEND);
    // S4: Data flag octet: bit0 endian, bit1 inline QoS, bit2 data, bit3 key, bits 4..7 clear.
    for (int m = 0; m < 16; ++m) { SubmsgData_t d; for (int i = 0; i < 4; ++i) d.SubmessageHeader.flags[i] = (m >> i) & 1;
        for (int i = 4; i < 8; ++i) d.SubmessageHeader.flags[i] = true;  // bits 4..7 must still be cleared
         CDRMessage_t out; C::initCDRMsg(&out, 400); C::createSubmessageData(&out, &d);
        CHECK(out.buffer[1] == m); CHECK((out.buffer[1] & 0xF0) == 0); }
    // S5: the .cpp ends by including the four submessage implementations in order.
    { auto n = C::submessageImplementations();
      CHECK(std::string(n[0]) == "DataMsg" && std::string(n[1]) == "HeartbeatMsg");
      CHECK(std::string(n[2]) == "AckNackMsg" && std::string(n[3]) == "GapMsg"); }
    U9281_DONE();
}

// Unit u2689cc8e8f — CdrMessageCreatorImpl.lean: header and submessage-header bytes, length = pos.
#include <cstdio>
#include <cstdlib>
#include <vector>

#include "moonds/rtps/CDRMessageCreator.hpp"

using namespace moonds::rtps;

static int failures = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

static uint16_t decodeU16(bool big, octet a, octet b) { return big ? uint16_t(a * 256 + b) : uint16_t(b * 256 + a); }

int main() {
    // createHeader: 'R','T','P','S', major, minor, vendor[0], vendor[1], then 12 guid-prefix octets.
    {
        Header_t h;
        h.version.major = 2; h.version.minor = 1; h.vendorId.v = {{0x01, 0x0F}};
        for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = octet(0xA0 + i);
        CDRMessage_t m;
        CHECK(CDRMessageCreator::createHeader(&m, &h));
        CHECK(m.buffer.size() == 20);                                                  // header_length
        CHECK(m.buffer[0] == 82 && m.buffer[1] == 84 && m.buffer[2] == 80 && m.buffer[3] == 83);  // header_magic
        CHECK(m.buffer[4] == 2);                                                       // header_major
        CHECK(m.buffer[5] == 1);                                                       // header_minor
        CHECK(m.buffer[6] == 0x01 && m.buffer[7] == 0x0F);                             // header_vendor
        for (int i = 0; i < 12; ++i) CHECK(m.buffer[8 + i] == octet(0xA0 + i));        // header_guid_suffix
        CHECK(m.length == m.w_pos && m.w_pos == 20);                                   // finish_header_length
    }
    // createSubmessageHeader: id, flags, 16-bit length in either byte order; 4 octets; length = pos.
    for (int big = 0; big <= 1; ++big) {
        CDRMessage_t m; CDRMessageCreator::initCDRMsg(&m, 64);
        m.msg_endian = big ? BIGEND : LITTLEEND;
        const octet pre = 0x55; CDRMessageCreator::addData(&m, &pre, 1);
        m.length = 0;
        SubmessageHeader_t sh; sh.submessageId = 0x15; sh.flags[0] = true; sh.flags[2] = true;
        CHECK(CDRMessageCreator::createSubmessageHeader(&m, &sh, 0x1234));
        CHECK(m.w_pos == 1 + 4);                                                       // subHeader_length
        CHECK(m.buffer[1] == 0x15 && m.buffer[2] == 0x05);                             // subHeader_id_flags
        if (big) CHECK(m.buffer[3] == 0x12 && m.buffer[4] == 0x34);                    // high byte first
        else     CHECK(m.buffer[3] == 0x34 && m.buffer[4] == 0x12);                    // low byte first
        CHECK(decodeU16(big != 0, m.buffer[3], m.buffer[4]) == 0x1234);                // subHeader_length_roundtrip
        CHECK(m.length == m.w_pos);                                                    // finish_length_eq_pos
    }
    // Every 16-bit length survives the round trip, in both byte orders.
    for (uint32_t len : {0u, 1u, 255u, 256u, 0x7FFFu, 65535u}) {
        for (int big = 0; big <= 1; ++big) {
            CDRMessage_t m; CDRMessageCreator::initCDRMsg(&m, 8); m.msg_endian = big ? BIGEND : LITTLEEND;
            SubmessageHeader_t sh;
            CDRMessageCreator::createSubmessageHeader(&m, &sh, uint16_t(len));
            CHECK(decodeU16(big != 0, m.buffer[2], m.buffer[3]) == len);
        }
    }
    if (failures) { std::printf("%d failure(s)\n", failures); return EXIT_FAILURE; }
    std::printf("test_u2689cc8e8f_creator_impl: all checks passed\n");
    return EXIT_SUCCESS;
}

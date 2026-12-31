// u0de454cd6f, CdrMessageCreatorImpl.lean: one check per theorem / source sentence.
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>

#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;

int main() {
    // § 16-bit encoding
    for (Endianness_t e : {BIGEND, LITTLEEND})
        for (uint32_t n : {0u, 1u, 255u, 256u, 0x1234u, 65535u}) {
            const auto b = encodeU16(e, static_cast<uint16_t>(n));
            CHECK(b.size() == 2);                                           // encodeU16_length
            CHECK(decodeU16(e, b[0], b[1]) == n);                           // encodeU16_roundtrip
            CHECK(b[0] < 256 && b[1] < 256);                                // encodeU16_bytes
        }
    CHECK(encodeU16(BIGEND, 0x1234)[0] == 0x12 && encodeU16(LITTLEEND, 0x1234)[0] == 0x34);

    // § header: createHeader writes headerBytes and sets length = pos = 20.
    Header_t h; h.vendorId.v = {{0x01, 0x0F}};
    for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = static_cast<octet>(0xA0 + i);
    CDRMessage_t m;
    CHECK(CDRMessageCreator::createHeader(&m, &h));
    CHECK(m.buffer[0] == 'R' && m.buffer[1] == 'T' && m.buffer[2] == 'P' && m.buffer[3] == 'S');  // header_magic
    CHECK(m.buffer[4] == h.version.major);                  // header_major
    CHECK(m.buffer[5] == h.version.minor);                  // header_minor
    CHECK(m.buffer[6] == 0x01 && m.buffer[7] == 0x0F);      // header_vendor
    CHECK(std::memcmp(m.buffer.data() + 8, h.guidPrefix.value.data(), 12) == 0);  // header_guid_suffix
    CHECK(m.buffer.size() == 20);                           // header_length
    const auto hb = headerBytes(h);
    CHECK(std::memcmp(hb.data(), m.buffer.data(), 20) == 0);
    CHECK(m.length == m.w_pos);                             // finish_length_eq_pos
    CHECK(m.w_pos == m.buffer.size());                      // finish_pos
    CHECK(m.length == 20);                                  // finish_header_length

    // § submessage header: id, flags, 16-bit length; 4 octets; the length round-trips.
    for (Endianness_t e : {BIGEND, LITTLEEND}) {
        CDRMessage_t s; s.msg_endian = e; CDRMessageCreator::initCDRMsg(&s);
        SubmessageHeader_t sh; sh.submessageId = HEARTBEAT; sh.flags[0] = true; sh.flags[1] = true;
        CHECK(CDRMessageCreator::createSubmessageHeader(&s, &sh, 28));
        CHECK(s.buffer.size() == 4);                                        // subHeader_length
        CHECK(s.buffer[0] == HEARTBEAT && s.buffer[1] == 0x03);             // subHeader_id_flags
        const auto lf = encodeU16(e, 28);
        CHECK(s.buffer[2] == lf[0] && s.buffer[3] == lf[1]);                // subHeader_length_field
        SubmessageHeader_t back; uint16_t len = 0;
        CHECK(parseSubmessageHeader(s.buffer.data(), 4, e, &back, &len));
        CHECK(len == 28 && back.submessageId == HEARTBEAT && back.flags[0] && back.flags[1] && !back.flags[2]);  // subHeader_length_roundtrip
        CHECK(s.length == s.w_pos);                                         // finish_length_eq_pos
        CHECK(!parseSubmessageHeader(s.buffer.data(), 3, e, &back, &len));
    }

    // § default endianness
    CHECK(defaultEndianFor(true, false).defined && defaultEndianFor(true, false).value == LITTLEEND);  // default_endian_little
    CHECK(defaultEndianFor(true, true).value == LITTLEEND);
    CHECK(defaultEndianFor(false, true).defined && defaultEndianFor(false, true).value == BIGEND);    // default_endian_big
    CHECK(!defaultEndianFor(false, false).defined);                                                  // default_endian_undefined
    {   // the constant matches the host's byte order (the reference leaves it undefined on GCC/Linux)
        const uint16_t one = 1; octet first; std::memcpy(&first, &one, 1);
        CHECK(DEFAULT_ENDIAN == (first == 1 ? LITTLEEND : BIGEND));
    }

    // § Data flag octet
    for (int v = 0; v < 16; ++v)
        CHECK(dataFlagsOctet(v & 1, v & 2, v & 4, v & 8) < 16);             // dataFlags_high_bits_clear
    CHECK(dataFlagsOctet(true, false, false, false) == 1);                  // dataFlags_endian_only
    CHECK(dataFlagsOctet(true, false, true, false) == 5);                   // dataFlags_endian_data
    CHECK(dataFlagsOctet(false, false, false, true) == 8);                  // dataFlags_key_only

    // § trailing includes: DataMsg, HeartbeatMsg, AckNackMsg, GapMsg; Data first, Gap last; each exists.
    const auto impls = CDRMessageCreator::submessageImplementations();
    CHECK(impls.size() == 4);                                               // trailing_includes_four
    CHECK(std::strcmp(impls.front(), "DataMsg") == 0 && std::strcmp(impls.back(), "GapMsg") == 0);  // trailing_includes_bounds
    for (const char* name : impls) {
        std::ifstream f(std::string(MOONDS_SOURCE_DIR) + "/src/rtps/" + name + ".cpp");
        CHECK(f.good());
    }
    DONE();
}

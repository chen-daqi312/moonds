// Unit u2689cc8e8f — CdrMessageCreatorImpl.lean § Data flag octet.
#include <cstdio>
#include <cstdlib>

#include "moonds/rtps/CDRMessageCreator.hpp"

using namespace moonds::rtps;

static int failures = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

static_assert(dataFlagsOctet(true, false, false, false) == 0x01, "dataFlags_endian_only");
static_assert(dataFlagsOctet(true, false, true, false) == 0x05, "dataFlags_endian_data (stateless writer)");
static_assert(dataFlagsOctet(false, false, false, true) == 0x08, "dataFlags_key_only");
static_assert(dataFlagsOctet(false, true, false, false) == 0x02, "bit1 inline QoS");

int main() {
    // dataFlags_high_bits_clear: all 16 combinations stay below 16, and each bit is its own flag.
    for (int v = 0; v < 16; ++v) {
        const bool e = v & 1, q = v & 2, d = v & 4, k = v & 8;
        const octet o = dataFlagsOctet(e, q, d, k);
        CHECK(o < 16);
        CHECK(o == v);
        SubmsgData_t s; s.endiannessFlag = e; s.inlineQosFlag = q; s.dataFlag = d; s.keyFlag = k;
        CHECK(s.headerFlags() == o);
    }
    // The DATA builder writes bits 0..3 only, even when header flags 4..7 are set.
    {
        SubmsgData_t s;
        for (int i = 0; i < 8; ++i) s.SubmessageHeader.flags[i] = false;
        s.SubmessageHeader.submessageId = DATA;
        s.SubmessageHeader.flags[0] = true; s.SubmessageHeader.flags[2] = true;
        s.SubmessageHeader.flags[5] = true; s.SubmessageHeader.flags[7] = true;
        s.serializedPayload = {1, 2, 3, 4};
        CDRMessage_t m; CDRMessageCreator::initCDRMsg(&m, 256);
        CHECK(CDRMessageCreator::createSubmessageData(&m, &s));
        CHECK(m.buffer.size() >= 2 && m.buffer[0] == DATA && m.buffer[1] == 0x05);
    }
    if (failures) { std::printf("%d failure(s)\n", failures); return EXIT_FAILURE; }
    std::printf("test_u2689cc8e8f_data_flags: all checks passed\n");
    return EXIT_SUCCESS;
}

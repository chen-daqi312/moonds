// RtpsHeaderEncoding.lean: one block per source-semantics statement (H1-H13).
// Built against the default sizes (20 / 4); H5 and the false branch of H12
// are covered by smoke_test_small. Exits non-zero on the first failure.

#include "eprosimartps/CDRMessageCreator.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>

#define EXPECT(cond, msg) do { if (!(cond)) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); } } while (0)

// A header with every field distinct, so each octet's position is checkable.
static Header_t sampleHeader()
{
    Header_t h;
    h.protocolVersion.major = 0x02u;
    h.protocolVersion.minor = 0x03u;
    h.vendorId.vendor[0] = 0x01u;
    h.vendorId.vendor[1] = 0x0Fu;
    for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = static_cast<uint8_t>(0xA0u + i);
    return h;
}

int main()
{
    static_assert(RTPSMESSAGE_HEADER_SIZE >= 20u, "this test needs the default header size");
    static_assert(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE >= 4u, "this test needs the default submessage header size");

    // H1: createHeader re-initialises to RTPSMESSAGE_HEADER_SIZE, keeps endianness,
    // and discards earlier contents.
    {
        CDRMessage_t m; m.msg_endian = LITTLEEND;
        CDRMessageCreator::initCDRMsg(&m, 64u);
        octet junk[30]; memset(junk, 0xEE, sizeof junk);
        CDRMessageCreator::addData(&m, junk, 30u);
        Header_t h = sampleHeader();
        EXPECT(CDRMessageCreator::createHeader(&m, &h), "H4: createHeader returns true");
        EXPECT(m.max_size == RTPSMESSAGE_HEADER_SIZE, "H1: message re-initialised to RTPSMESSAGE_HEADER_SIZE");
        EXPECT(m.msg_endian == LITTLEEND, "H1: endianness kept");
        EXPECT(m.w_pos == 20u, "H1/H4: earlier contents discarded, exactly twenty octets held");
    }

    // H2/H3: 'R' 'T' 'P' 'S', major, minor, vendor[0], vendor[1], guidPrefix[0..11].
    {
        CDRMessage_t m;
        Header_t h = sampleHeader();
        CDRMessageCreator::createHeader(&m, &h);
        const octet magic[4] = {0x52, 0x54, 0x50, 0x53};
        EXPECT(memcmp(m.buffer, magic, 4) == 0, "H3: magic is 0x52 0x54 0x50 0x53");
        EXPECT(m.buffer[4] == 0x02 && m.buffer[5] == 0x03, "H2: version major then minor");
        EXPECT(m.buffer[6] == 0x01 && m.buffer[7] == 0x0F, "H2: vendorId[0] then vendorId[1]");
        bool ok = true;
        for (int i = 0; i < 12; ++i) ok = ok && m.buffer[8 + i] == 0xA0u + i;
        EXPECT(ok, "H2: guidPrefix[0..11] in order at octets 8..19");
    }

    // H6: the header octets do not depend on the message endianness.
    {
        CDRMessage_t be, le; be.msg_endian = BIGEND; le.msg_endian = LITTLEEND;
        Header_t h = sampleHeader();
        CDRMessageCreator::createHeader(&be, &h);
        CDRMessageCreator::createHeader(&le, &h);
        EXPECT(be.w_pos == le.w_pos && memcmp(be.buffer, le.buffer, 20) == 0,
               "H6: BIGEND and LITTLEEND headers are byte-identical");
    }

    // H7/H8/H12/H13: re-init to 4 octets keeping endianness; id, flags, then the
    // submsgsize argument (not submessageLength) in the message's byte order.
    {
        SubmessageHeader_t smh;
        smh.submessageId = static_cast<octet>(HEARTBEAT);
        smh.submessageLength = 0xBEEFu;          // H13: must not be read

        CDRMessage_t be; be.msg_endian = BIGEND;
        CDRMessageCreator::initCDRMsg(&be, 64u);
        EXPECT(CDRMessageCreator::createSubmessageHeader(&be, &smh, 0x0164u), "H12: true with the default size");
        EXPECT(be.max_size == RTPSMESSAGE_SUBMESSAGEHEADER_SIZE && be.msg_endian == BIGEND,
               "H7: re-initialised to RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, endianness kept");
        EXPECT(be.w_pos == 4u, "H12: exactly four octets");
        EXPECT(be.buffer[0] == 0x07 && be.buffer[1] == 0x00, "H8: id octet then flags octet");
        EXPECT(be.buffer[2] == 0x01 && be.buffer[3] == 0x64, "H8/H13: BIGEND size is submsgsize high-then-low");

        CDRMessage_t le; le.msg_endian = LITTLEEND;
        CDRMessageCreator::createSubmessageHeader(&le, &smh, 0x0164u);
        EXPECT(le.msg_endian == LITTLEEND, "H7: LITTLEEND kept");
        EXPECT(le.buffer[2] == 0x64 && le.buffer[3] == 0x01, "H8/H13: LITTLEEND size is submsgsize low-then-high");
    }

    // H9/H10/H11: for all 256 flag patterns the octet has bit i set exactly when
    // flags[i] is set, so the eight flags read back; the loop terminates (H11).
    {
        for (unsigned pattern = 0; pattern < 256u; ++pattern) {
            SubmessageHeader_t smh;
            smh.submessageId = static_cast<octet>(DATA);
            for (int i = 0; i < 8; ++i) smh.flags[i] = ((pattern >> i) & 1u) != 0u;
            CDRMessage_t m;
            CDRMessageCreator::createSubmessageHeader(&m, &smh, 0u);
            const octet flagsByte = m.buffer[1];
            EXPECT(flagsByte == pattern, "H9/H10: flags octet equals OR of BIT(i) over set flags");
            for (int i = 0; i < 8; ++i) {
                bool back = (flagsByte & BIT(i)) != 0;
                EXPECT(back == smh.flags[i], "H9: each flag reads back from its bit");
            }
        }
    }

    printf("OK: RtpsHeaderEncoding H1-H13\n");
    return 0;
}


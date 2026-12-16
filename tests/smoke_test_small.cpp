// Smoke test for unit uf2f42f4db3, built with RTPSMESSAGE_HEADER_SIZE=8 and
// RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=3 so the overflow branches run.
#include "eprosimartps/CDRMessageCreator.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>

#define EXPECT(cond, msg) do { if (!(cond)) { \
    fprintf(stderr, "FAIL: %s\n", msg); exit(1); } } while (0)

static_assert(RTPSMESSAGE_HEADER_SIZE == 8u, "built with the undersized header");
static_assert(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 3u, "built with the undersized submessage header");

int main()
{
    // H5: size < 20 -> overflow caught, false, first RTPSMESSAGE_HEADER_SIZE octets kept.
    {
        Header_t h;
        h.vendorId.vendor[0] = 0x01; h.vendorId.vendor[1] = 0x0F;
        CDRMessage_t m; m.msg_endian = LITTLEEND;
        EXPECT(!CDRMessageCreator::createHeader(&m, &h), "H5: createHeader returns false");
        const octet expect[8] = {0x52, 0x54, 0x50, 0x53, 2, 1, 0x01, 0x0F};
        EXPECT(m.w_pos == 8u && m.max_size == 8u && memcmp(m.buffer, expect, 8) == 0,
               "H5: message holds the first RTPSMESSAGE_HEADER_SIZE header octets");
        EXPECT(m.msg_endian == LITTLEEND, "H1: endianness kept on the failing path");
    }
    // H12: size < 4 -> false; id and flags fit, the size ushort does not.
    {
        SubmessageHeader_t smh; smh.submessageId = DATA; smh.flags[0] = true;
        CDRMessage_t be; be.msg_endian = BIGEND;        // swapped branch (S12)
        EXPECT(!CDRMessageCreator::createSubmessageHeader(&be, &smh, 0x0102u),
               "H12: false when the submessage header does not fit");
        EXPECT(be.w_pos == 3u && be.buffer[0] == DATA && be.buffer[1] == 0x01 &&
               be.buffer[2] == 0x01,
               "H12/S12: swapped branch writes the high size byte before the throw");
        CDRMessage_t le; le.msg_endian = LITTLEEND;     // native branch (S12)
        EXPECT(!CDRMessageCreator::createSubmessageHeader(&le, &smh, 0x0102u),
               "H12: false in the native branch too");
        EXPECT(le.w_pos == 2u, "H12/S12: native branch writes no size byte");
    }
    printf("OK: undersized-header smoke tests passed\n");
    return 0;
}

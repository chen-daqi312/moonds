// Unit u2689cc8e8f — CdrMessage.lean: one check per sentence of the CDRMessage abstraction.
#include <cstdio>
#include <cstdlib>
#include <vector>

#include "moonds/rtps/CDRMessage.hpp"

using namespace moonds::rtps;

static int failures = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

int main() {
    // initCDRMsg(size): empty buffer, pos 0, capacity size, well-formed.
    {
        CDRMessage_t m;
        CHECK(CDRMessage::initCDRMsg(&m, 64));
        CHECK(m.w_pos == 0 && m.buffer.empty() && m.max_size == 64);
        CHECK(m.w_pos <= m.buffer.size() && m.buffer.size() <= m.max_size);
    }
    // initCDRMsg(): protocol-defined default size (10000).
    {
        CDRMessage_t m(16);
        CHECK(CDRMessage::initCDRMsg(&m));
        CHECK(RTPS_MESSAGE_DEFAULT_SIZE == 10000);
        CHECK(m.max_size == RTPS_MESSAGE_DEFAULT_SIZE && m.w_pos == 0 && m.buffer.empty());
    }
    // addData appends n bytes, advances pos by n; fails exactly when capacity would be exceeded.
    {
        CDRMessage_t m; CDRMessage::initCDRMsg(&m, 6);
        const octet a[4] = {1, 2, 3, 4};
        CHECK(CDRMessage::addData(&m, a, 4));
        CHECK(m.w_pos == 4 && m.buffer == std::vector<octet>({1, 2, 3, 4}));
        CHECK(!CDRMessage::addData(&m, a, 3));                 // 4 + 3 > 6
        CHECK(m.w_pos == 4 && m.buffer.size() == 4);           // nothing written on failure
        CHECK(CDRMessage::addData(&m, a, 2));                  // 4 + 2 == 6 fits
        CHECK(m.w_pos <= m.buffer.size() && m.buffer.size() <= m.max_size);
    }
    // addDataReversed appends the bytes reversed, same cursor advance.
    {
        CDRMessage_t m; CDRMessage::initCDRMsg(&m, 8);
        const octet a[3] = {7, 8, 9};
        CHECK(CDRMessage::addDataReversed(&m, a, 3));
        CHECK(m.w_pos == 3 && m.buffer == std::vector<octet>({9, 8, 7}));
    }
    // Scalar widths: octet 1, uint16 2, int32/uint32 4, int64 8, entityId 4, seqnum 8, set >= 12, param >= 4.
    {
        CDRMessage_t m; CDRMessage::initCDRMsg(&m, 200);
        uint32_t p = m.w_pos;
        CHECK(CDRMessage::addOctet(&m, 0xAB) && m.w_pos == p + 1); p = m.w_pos;
        CHECK(CDRMessage::addUInt16(&m, 0x1234) && m.w_pos == p + 2); p = m.w_pos;
        CHECK(CDRMessage::addInt32(&m, -5) && m.w_pos == p + 4); p = m.w_pos;
        CHECK(CDRMessage::addUInt32(&m, 5u) && m.w_pos == p + 4); p = m.w_pos;
        CHECK(CDRMessage::addInt64(&m, -7) && m.w_pos == p + 8); p = m.w_pos;
        EntityId_t e; e.value = {{1, 2, 3, 4}};
        CHECK(CDRMessage::addEntityId(&m, &e) && m.w_pos == p + 4); p = m.w_pos;
        SequenceNumber_t sn; sn.high = 1; sn.low = 2;
        CHECK(CDRMessage::addSequenceNumber(&m, &sn) && m.w_pos == p + 8); p = m.w_pos;
        SequenceNumberSet_t sns; sns.base = sn; sns.numBits = 0;
        CHECK(CDRMessage::addSequenceNumberSet(&m, &sns) && m.w_pos >= p + 12); p = m.w_pos;
        Parameter_t prm; prm.pid = 0x0015; prm.value = {1, 2, 3, 4};
        CHECK(CDRMessage::addParameter(&m, &prm) && m.w_pos >= p + 4);
    }
    // appendMsg(a, b) == addData(a, b.buffer, b.length): cursor +|b|, buffer a ++ b.
    {
        CDRMessage_t a, b; CDRMessage::initCDRMsg(&a, 16); CDRMessage::initCDRMsg(&b, 16);
        const octet x[2] = {1, 2}, y[3] = {3, 4, 5};
        CDRMessage::addData(&a, x, 2); CDRMessage::addData(&b, y, 3);
        CHECK(CDRMessage::appendMsg(&a, &b));
        CHECK(a.w_pos == 5 && a.buffer == std::vector<octet>({1, 2, 3, 4, 5}));
    }
    // readData: n bytes from pos, pos += n; fails when fewer than n remain. Round-trip with addData.
    {
        CDRMessage_t m; CDRMessage::initCDRMsg(&m, 16);
        const octet pre[2] = {0xEE, 0xFF}, bs[4] = {10, 20, 30, 40};
        CDRMessage::addData(&m, pre, 2);
        CDRMessage::addData(&m, bs, 4);
        m.w_pos = 2;                                            // back to the write position of bs
        octet out[4] = {0, 0, 0, 0};
        CHECK(CDRMessage::readData(&m, out, 4));
        CHECK(m.w_pos == 6 && out[0] == 10 && out[1] == 20 && out[2] == 30 && out[3] == 40);
        CHECK(!CDRMessage::readData(&m, out, 1));               // nothing left
        CHECK(m.w_pos == 6);
        m.w_pos = 2;
        CHECK(CDRMessage::readDataReversed(&m, out, 4));        // read n and reverse
        CHECK(m.w_pos == 6 && out[0] == 40 && out[3] == 10);
    }
    // Scalar reads are symmetric to adds: octet +1, int16/uint16 +2, int32/uint32 +4, seqnum +8.
    {
        CDRMessage_t m; CDRMessage::initCDRMsg(&m, 64); m.msg_endian = BIGEND;
        CDRMessage::addOctet(&m, 9); CDRMessage::addUInt16(&m, 0xBEEF); CDRMessage::addUInt16(&m, 0xFFFE);
        CDRMessage::addInt32(&m, -3); CDRMessage::addUInt32(&m, 77u);
        SequenceNumber_t sn; sn.high = 4; sn.low = 5; CDRMessage::addSequenceNumber(&m, &sn);
        m.w_pos = 0;
        octet o = 0; uint16_t u16 = 0; int16_t i16 = 0; int32_t i32 = 0; uint32_t u32 = 0; SequenceNumber_t r;
        CHECK(CDRMessage::readOctet(&m, &o) && o == 9 && m.w_pos == 1);
        CHECK(CDRMessage::readUInt16(&m, &u16) && u16 == 0xBEEF && m.w_pos == 3);
        CHECK(CDRMessage::readInt16(&m, &i16) && i16 == -2 && m.w_pos == 5);
        CHECK(CDRMessage::readInt32(&m, &i32) && i32 == -3 && m.w_pos == 9);
        CHECK(CDRMessage::readUInt32(&m, &u32) && u32 == 77u && m.w_pos == 13);
        CHECK(CDRMessage::readSequenceNumber(&m, &r) && r.high == 4 && r.low == 5u && m.w_pos == 21);
    }
    if (failures) { std::printf("%d failure(s)\n", failures); return EXIT_FAILURE; }
    std::printf("test_u2689cc8e8f_cdr_message: all checks passed\n");
    return EXIT_SUCCESS;
}

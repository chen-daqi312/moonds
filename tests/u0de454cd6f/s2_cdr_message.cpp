// u0de454cd6f, CdrMessage.lean: one check per theorem / source sentence, in the theory's order.
#include <vector>

#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;

int main() {
    // § initCDRMsg(size): empty buffer of capacity size, pos = 0, well-formed.
    CDRMessage_t m;
    CHECK(CDRMessage::initCDRMsg(&m, 64));
    CHECK(m.w_pos == 0);                                    // initMsg_cursor_zero
    CHECK(m.buffer.empty());                                // initMsg_buffer_empty
    CHECK(m.max_size == 64);                                // initMsg_cap_eq_size
    CHECK(CDRMessage::wellFormed(&m));                      // initMsg_wf
    CDRMessage_t d;
    CHECK(CDRMessage::initCDRMsg(&d));
    CHECK(d.max_size == RTPS_MESSAGE_DEFAULT_SIZE && RTPS_MESSAGE_DEFAULT_SIZE == 10000);  // initMsg_default_cap
    CHECK(CDRMessage::wellFormed(&d));                      // initMsg_default_wf

    // § addData: fails exactly when written + n > cap; advances by n; extends the buffer; keeps wf.
    CDRMessage_t a; CDRMessage::initCDRMsg(&a, 6);
    const octet four[4] = {1, 2, 3, 4};
    CHECK(CDRMessage::addData(&a, four, 4));
    CHECK(a.w_pos == 4);                                    // addData_cursor
    CHECK((a.buffer == std::vector<octet>{1, 2, 3, 4}));    // addData_buffer
    CHECK(CDRMessage::wellFormed(&a));                      // addData_wf
    CHECK(!CDRMessage::addData(&a, four, 3));               // addData_none_iff (4 + 3 > 6)
    CHECK(a.w_pos == 4 && a.buffer.size() == 4);
    CHECK(CDRMessage::setPos(&a, 0));                       // cursor rewound for reading ...
    CHECK(!CDRMessage::addData(&a, four, 3));               // ... the guard is on written bytes, not the cursor
    CHECK(CDRMessage::addData(&a, four, 2) && a.buffer.size() == 6 && a.w_pos == 2);
    CHECK(CDRMessage::wellFormed(&a));

    // § addDataReversed: same count, reversed payload.
    CDRMessage_t r; CDRMessage::initCDRMsg(&r, 8);
    CHECK(CDRMessage::addDataReversed(&r, four, 4));
    CHECK(r.w_pos == 4);                                    // addDataRev_cursor
    CHECK((r.buffer == std::vector<octet>{4, 3, 2, 1}));    // addDataRev_buffer

    // § scalar adds: wire widths.
    CDRMessage_t s; CDRMessage::initCDRMsg(&s, 200);
    uint16_t p = s.w_pos;
    CDRMessage::addOctet(&s, 7);        CHECK(s.w_pos == p + 1); p = s.w_pos;  // addOctet_cursor_succ
    CDRMessage::addUInt16(&s, 0xBEEF);  CHECK(s.w_pos == p + 2); p = s.w_pos;  // addUInt16_cursor
    CDRMessage::addInt32(&s, -5);       CHECK(s.w_pos == p + 4); p = s.w_pos;  // addInt32_cursor
    CDRMessage::addUInt32(&s, 9u);      CHECK(s.w_pos == p + 4); p = s.w_pos;  // addUInt32_cursor
    CDRMessage::addInt64(&s, -1234567890123LL); CHECK(s.w_pos == p + 8); p = s.w_pos;  // addInt64_cursor
    EntityId_t eid(1, 2, 3, 0xC2);
    CDRMessage::addEntityId(&s, &eid);  CHECK(s.w_pos == p + 4); p = s.w_pos;  // addEntityId_cursor
    SequenceNumber_t sn; sn.high = -2; sn.low = 77;
    CDRMessage::addSequenceNumber(&s, &sn); CHECK(s.w_pos == p + 8); p = s.w_pos;  // addSequenceNumber_cursor
    SequenceNumberSet_t set; set.base.low = 10; set.numBits = 40; set.bitmap = {0xF0000000u};  // 2 words needed
    CHECK(CDRMessage::sequenceNumberSetWireSize(&set) == 12 + 2 * 4);
    CDRMessage::addSequenceNumberSet(&s, &set);
    CHECK(s.w_pos == p + 20 && s.w_pos >= p + 12); p = s.w_pos;  // addSequenceNumberSet_cursor_ge (12 + ceil/32*4)
    SequenceNumberSet_t none; none.numBits = 0; none.bitmap = {1u, 2u};  // no bit => no word written
    CHECK(CDRMessage::sequenceNumberSetWireSize(&none) == 12);
    Parameter_t prm; prm.pid = 0x0070; prm.value = {9, 9, 9, 9};
    CDRMessage::addParameter(&s, &prm); CHECK(s.w_pos == p + 4 + 4 && s.w_pos >= p + 4); p = s.w_pos;  // addParameter_cursor_ge

    // § appendMsg: a's cursor advances by b's length; buffer is a ++ b.
    CDRMessage_t x, y; CDRMessage::initCDRMsg(&x, 16); CDRMessage::initCDRMsg(&y, 16);
    CDRMessage::addData(&x, four, 2); CDRMessage::addData(&y, four, 3);
    CHECK(CDRMessage::appendMsg(&x, &y));
    CHECK(x.w_pos == 5);                                    // appendMsg_cursor
    CHECK((x.buffer == std::vector<octet>{1, 2, 1, 2, 3})); // appendMsg_buffer_eq

    // § readData: fails iff fewer than n remain; advances by n; returns n bytes.
    CHECK(CDRMessage::setPos(&x, 1));
    octet out[8] = {0};
    CHECK(!CDRMessage::readData(&x, out, 5) && x.w_pos == 1);   // readData_none_iff
    CHECK(CDRMessage::readData(&x, out, 3));
    CHECK(x.w_pos == 4);                                    // readData_cursor
    CHECK(out[0] == 2 && out[1] == 1 && out[2] == 2);       // readData_length (exactly n bytes)
    CHECK(!CDRMessage::setPos(&x, 6));                      // cursor never past the written bytes

    // § round trip: bytes written at position p read back from p.
    for (Endianness_t e : {BIGEND, LITTLEEND}) {
        CDRMessage_t t; t.msg_endian = e; CDRMessage::initCDRMsg(&t, 128);
        const octet prefix[3] = {0xAA, 0xBB, 0xCC};
        CDRMessage::addData(&t, prefix, 3);
        const uint16_t at = t.w_pos;
        CDRMessage::addData(&t, four, 4);
        CDRMessage::addUInt16(&t, 0x1234); CDRMessage::addInt32(&t, -7); CDRMessage::addUInt32(&t, 0xDEADBEEFu);
        CDRMessage::addInt64(&t, -9876543210LL); CDRMessage::addEntityId(&t, &eid);
        CDRMessage::addSequenceNumber(&t, &sn); CDRMessage::addSequenceNumberSet(&t, &set);
        CDRMessage::addDataReversed(&t, four, 4);
        CHECK(CDRMessage::setPos(&t, at));
        octet b[4]; uint16_t u16; int16_t i16; int32_t i32; uint32_t u32; int64_t i64; EntityId_t ei; SequenceNumber_t sq;
        SequenceNumberSet_t ss;
        CHECK(CDRMessage::readData(&t, b, 4) && b[0] == 1 && b[3] == 4);   // addData_readData_roundtrip
        uint16_t q = t.w_pos;
        CHECK(CDRMessage::readUInt16(&t, &u16) && u16 == 0x1234 && t.w_pos == q + 2);  // readUInt16_cursor
        CHECK(CDRMessage::setPos(&t, q) && CDRMessage::readInt16(&t, &i16) && i16 == 0x1234 && t.w_pos == q + 2);  // readInt16_cursor
        q = t.w_pos;
        CHECK(CDRMessage::readInt32(&t, &i32) && i32 == -7 && t.w_pos == q + 4);       // readInt32_cursor
        q = t.w_pos;
        CHECK(CDRMessage::readUInt32(&t, &u32) && u32 == 0xDEADBEEFu && t.w_pos == q + 4);  // readUInt32_cursor
        q = t.w_pos;
        CHECK(CDRMessage::readInt64(&t, &i64) && i64 == -9876543210LL && t.w_pos == q + 8);  // addRead_int64_size_eq
        q = t.w_pos;
        CHECK(CDRMessage::readEntityId(&t, &ei) && ei.value == eid.value && t.w_pos == q + 4);  // readEntityId_cursor
        q = t.w_pos;
        CHECK(CDRMessage::readSequenceNumber(&t, &sq) && sq.high == -2 && sq.low == 77 && t.w_pos == q + 8);  // readSequenceNumber_cursor
        q = t.w_pos;
        CHECK(CDRMessage::readSequenceNumberSet(&t, &ss) && ss.numBits == 40 && ss.bitmap.size() == 2 &&
              ss.bitmap[0] == 0xF0000000u && ss.bitmap[1] == 0 && t.w_pos == q + 20);
        q = t.w_pos;
        CHECK(CDRMessage::readDataReversed(&t, b, 4) && b[0] == 1 && b[3] == 4 && t.w_pos == q + 4);  // readDataRev_cursor
        octet o;
        CHECK(!CDRMessage::readOctet(&t, &o));             // nothing remains
        CHECK(CDRMessage::setPos(&t, 0) && CDRMessage::readOctet(&t, &o) && o == 0xAA && t.w_pos == 1);  // readOctet_cursor_succ
    }

    // § readParameterList: each parameter advances >= 4; stops after PID_SENTINEL.
    CDRMessage_t pl; CDRMessage::initCDRMsg(&pl, 64);
    Parameter_t sentinel; sentinel.pid = PID_SENTINEL;
    CDRMessage::addParameter(&pl, &prm); CDRMessage::addParameter(&pl, &sentinel);
    CDRMessage::setPos(&pl, 0);
    std::vector<Parameter_t> list; int16_t size = 0;
    CHECK(CDRMessage::readParameterList(&pl, &list, &size));
    CHECK(list.size() == 1 && size == 8 + 4 && size >= 4 * 2);  // readParameterList_cursor_ge

    // § symmetric sizes
    CHECK(sizeof(uint16_t) == 2 && sizeof(int32_t) == 4 && sizeof(int64_t) == 8 &&
          sizeof(EntityId_t) == 4 && sizeof(SequenceNumber_t) == 8);  // addRead_*_size_eq
    DONE();
}

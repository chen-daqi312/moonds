// CdrMessageBuffer.lean: one block per source-semantics statement (S1-S16)
// that smoke_test.cpp does not already assert. Exits non-zero on the first failure.

#include "eprosimartps/CDRMessageCreator.h"
#include "eprosimartps/rtps_error_codes.h"

#include <cstdio>
#include <cstdlib>

#define EXPECT(cond, msg) do { if (!(cond)) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); } } while (0)

// Runs f and reports whether it threw ERR_CDRMESSAGE_BUFFER_FULL.
template <typename F> static bool throwsFull(F f)
{
    try { f(); } catch (int e) { return e == ERR_CDRMESSAGE_BUFFER_FULL; }
    return false;
}

int main()
{
    // S1: with gcc on Linux DEFAULT_ENDIAN is LITTLEEND, so a LITTLEEND message
    // takes addUshort's native branch: one 2-byte addData, nothing written when
    // only one byte is free (S12), low byte first when it fits (S11).
    {
        CDRMessage_t m; m.msg_endian = LITTLEEND;
        CDRMessageCreator::initCDRMsg(&m, 1u);
        EXPECT(throwsFull([&] { CDRMessageCreator::addUshort(&m, 0xABCDu); }),
               "S1: LITTLEEND addUshort must throw with one free byte");
        EXPECT(m.w_pos == 0u, "S1: LITTLEEND is the native branch (no partial write)");
        CDRMessageCreator::initCDRMsg(&m, 2u);
        CDRMessageCreator::addUshort(&m, 0xABCDu);
        EXPECT(m.buffer[0] == 0xCD && m.buffer[1] == 0xAB, "S1/S11: native branch is low-then-high");
    }

    // S2: default-constructed message.
    {
        CDRMessage_t m;
        EXPECT(m.w_pos == 0u && m.buffer == nullptr && m.max_size == RTPSMESSAGE_MAX_SIZE &&
               m.msg_endian == BIGEND, "S2: default message is empty, unallocated, max size, BIGEND");
    }

    // S3: re-initialising discards contents and keeps msg_endian.
    {
        CDRMessage_t m; m.msg_endian = LITTLEEND;
        CDRMessageCreator::initCDRMsg(&m, 8u);
        octet b[3] = {1, 2, 3};
        CDRMessageCreator::addData(&m, b, 3u);
        CDRMessageCreator::initCDRMsg(&m, 16u);
        EXPECT(m.w_pos == 0u && m.max_size == 16u && m.msg_endian == LITTLEEND,
               "S3: initCDRMsg(msg,size) resets w_pos, sets max_size, keeps endian");
    }

    // S4: initCDRMsg(msg) uses RTPSMESSAGE_MAX_SIZE.
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m);
        EXPECT(m.max_size == RTPSMESSAGE_MAX_SIZE && m.w_pos == 0u, "S4: default size is RTPSMESSAGE_MAX_SIZE");
    }

    // S5: throws exactly when w_pos + length > max_size (boundary: == max_size fits).
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m, 4u);
        octet b[4] = {9, 9, 9, 9};
        CDRMessageCreator::addData(&m, b, 2u);
        EXPECT(!throwsFull([&] { CDRMessageCreator::addData(&m, b, 2u); }), "S5: w_pos+length == max_size fits");
        EXPECT(m.w_pos == 4u, "S6: w_pos advanced to max_size");
        EXPECT(throwsFull([&] { CDRMessageCreator::addData(&m, b, 1u); }), "S5: one byte past max_size throws");
        EXPECT(m.w_pos == 4u, "S5: failed addData leaves w_pos untouched");
        EXPECT(throwsFull([&] { CDRMessageCreator::addData(&m, b, 0xFFFFFFFFu); }),
               "S5: a length that would wrap the uint32 sum still throws");
    }

    // S7: no writer changes max_size or msg_endian, whether it succeeds or throws.
    {
        const Endianness_t ends[2] = {BIGEND, LITTLEEND};
        for (int k = 0; k < 2; ++k) {
            CDRMessage_t m; m.msg_endian = ends[k];
            CDRMessageCreator::initCDRMsg(&m, 7u);
            octet b[8] = {0};
            EntityId_t id; Parameter_t p; p.parameterId = 1u; p.setValue(b, 2u);
            CDRMessage_t other; CDRMessageCreator::initCDRMsg(&other, 8u);
            CDRMessageCreator::addData(&other, b, 8u);
            CDRMessageCreator::addOctet(&m, 1u);
            CDRMessageCreator::addUshort(&m, 2u);
            CDRMessageCreator::addDataReversed(&m, b, 1u);
            throwsFull([&] { CDRMessageCreator::addEntityId(&m, &id); });
            throwsFull([&] { CDRMessageCreator::addParameter(&m, &p); });
            throwsFull([&] { CDRMessageCreator::appendMsg(&m, &other); });
            EXPECT(m.max_size == 7u && m.msg_endian == ends[k], "S7: writers keep max_size and msg_endian");
        }
    }

    // S8: addDataReversed has addData's capacity check and leaves the message untouched on overflow.
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m, 2u);
        octet b[3] = {1, 2, 3};
        EXPECT(throwsFull([&] { CDRMessageCreator::addDataReversed(&m, b, 3u); }), "S8: reversed overflow throws");
        EXPECT(m.w_pos == 0u, "S8: reversed overflow writes nothing");
        CDRMessageCreator::addDataReversed(&m, b, 2u);
        EXPECT(m.buffer[0] == 2 && m.buffer[1] == 1, "S8: data[length-1-i] at w_pos+i");
    }

    // S9: addOctet throws on a full buffer like addData of one byte.
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m, 1u);
        CDRMessageCreator::addOctet(&m, 0x7Fu);
        EXPECT(throwsFull([&] { CDRMessageCreator::addOctet(&m, 0u); }) && m.w_pos == 1u,
               "S9: addOctet on a full buffer throws and writes nothing");
    }

    // S10: octets one by one == one addData when they fit; when they do not,
    // the octets that fit are written before the throw.
    {
        octet b[5] = {0x10, 0x20, 0x30, 0x40, 0x50};
        CDRMessage_t a, c;
        CDRMessageCreator::initCDRMsg(&a, 5u);
        CDRMessageCreator::initCDRMsg(&c, 5u);
        for (int i = 0; i < 5; ++i) CDRMessageCreator::addOctet(&a, b[i]);
        CDRMessageCreator::addData(&c, b, 5u);
        bool same = a.w_pos == c.w_pos;
        for (int i = 0; i < 5; ++i) same = same && a.buffer[i] == c.buffer[i];
        EXPECT(same, "S10: octet-by-octet equals addData when it fits");

        CDRMessage_t s;
        CDRMessageCreator::initCDRMsg(&s, 3u);
        EXPECT(throwsFull([&] { for (int i = 0; i < 5; ++i) CDRMessageCreator::addOctet(&s, b[i]); }),
               "S10: octet-by-octet overflow throws");
        EXPECT(s.w_pos == 3u && s.buffer[0] == 0x10 && s.buffer[2] == 0x30,
               "S10: the octets that fit are written before the throw");
    }

    // S12: the swapped branch with exactly one free byte writes the high byte, then throws.
    {
        CDRMessage_t m; m.msg_endian = BIGEND;
        CDRMessageCreator::initCDRMsg(&m, 1u);
        EXPECT(throwsFull([&] { CDRMessageCreator::addUshort(&m, 0xABCDu); }), "S12: swapped branch throws");
        EXPECT(m.w_pos == 1u && m.buffer[0] == 0xAB, "S12: swapped branch wrote the high byte first");
    }

    // S14: swapped endianness writes id and length high-then-low and the value reversed.
    {
        CDRMessage_t m; m.msg_endian = BIGEND;
        CDRMessageCreator::initCDRMsg(&m, 16u);
        octet v[3] = {0x11, 0x22, 0x33};
        Parameter_t p; p.parameterId = 0x0102u; p.setValue(v, 3u);
        CDRMessageCreator::addParameter(&m, &p);
        const octet want[7] = {0x01, 0x02, 0x00, 0x03, 0x33, 0x22, 0x11};
        bool ok = m.w_pos == 7u;
        for (int i = 0; i < 7; ++i) ok = ok && m.buffer[i] == want[i];
        EXPECT(ok, "S14: BIGEND parameter = id hi-lo, length hi-lo, value reversed");
    }

    // S15: appendMsg copies exactly second.w_pos bytes, and throws when they do not fit.
    {
        CDRMessage_t first, second;
        CDRMessageCreator::initCDRMsg(&first, 2u);
        CDRMessageCreator::initCDRMsg(&second, 8u);
        octet b[3] = {7, 8, 9};
        CDRMessageCreator::addData(&second, b, 3u);
        EXPECT(throwsFull([&] { CDRMessageCreator::appendMsg(&first, &second); }) && first.w_pos == 0u,
               "S15: appendMsg overflow throws and writes nothing");
    }

    // S16: w_pos <= max_size after every writer, including failed ones.
    {
        CDRMessage_t m; m.msg_endian = BIGEND;
        CDRMessageCreator::initCDRMsg(&m, 5u);
        octet b[4] = {1, 2, 3, 4};
        EntityId_t id;
        for (int step = 0; step < 6; ++step) {
            throwsFull([&] { CDRMessageCreator::addUshort(&m, 0x0102u); });
            EXPECT(m.w_pos <= m.max_size, "S16: invariant after addUshort");
            throwsFull([&] { CDRMessageCreator::addEntityId(&m, &id); });
            EXPECT(m.w_pos <= m.max_size, "S16: invariant after addEntityId");
            throwsFull([&] { CDRMessageCreator::addDataReversed(&m, b, 4u); });
            EXPECT(m.w_pos <= m.max_size, "S16: invariant after addDataReversed");
        }
        EXPECT(m.w_pos == 5u, "S16: buffer ends exactly full");
    }

    printf("OK: CdrMessageBuffer S1-S16\n");
    return 0;
}


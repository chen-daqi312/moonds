#include "moonds/rtps/CDRMessageCreator.hpp"

#include <cstdio>
#include <functional>
#include <memory>
#include <vector>

using namespace moonds::rtps;

static int failures = 0;
static int checks = 0;
#define CHECK(c) do { ++checks; if (!(c)) { std::fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

static std::vector<std::uint8_t> written(const CDRMessage_t& m) {
    return std::vector<std::uint8_t>(m.buffer.begin(), m.buffer.begin() + m.w_pos);
}
using V = std::vector<std::uint8_t>;

static bool throws101(const std::function<void()>& f);

int main() {
    CDRMessageCreator c;

    // --- cdr_message_buffer ---
    {  // default_wPos, default_maxSize, default_endian, default_free_noop
        auto m = std::make_unique<CDRMessage_t>();
        CHECK(m->w_pos == 0);
        CHECK(m->max_size == RTPSMESSAGE_MAX_SIZE);
        CHECK(m->msg_endian == BIGEND && static_cast<int>(BIGEND) == 0);
        CHECK(m->buffer.empty());
        m.reset();
    }
    {  // init_then_free, init_capacity
        auto m = std::make_unique<CDRMessage_t>();
        c.initCDRMsg(m.get(), 8);
        CHECK(m->w_pos == 0 && m->max_size == 8 && m->buffer.size() == 8);
        V eight(8, 7);
        CHECK(c.addData(m.get(), eight.data(), 8));
        CHECK(throws101([&] { c.addOctet(m.get(), 1); }));
        m.reset();
    }
    {  // init_default: RTPSMESSAGE_MAX_SIZE, resets w_pos, keeps endian
        CDRMessage_t m;
        m.msg_endian = LITTLEEND;
        c.initCDRMsg(&m, 4);
        c.addOctet(&m, 1);
        c.initCDRMsg(&m);
        CHECK(m.w_pos == 0 && m.max_size == RTPSMESSAGE_MAX_SIZE && m.msg_endian == LITTLEEND);
    }
    {  // appendMsg_spec / appendMsg_eq
        CDRMessage_t a, b;
        c.initCDRMsg(&a, 6);
        c.initCDRMsg(&b, 6);
        c.addOctet(&a, 1); c.addOctet(&a, 2);
        c.addOctet(&b, 3); c.addOctet(&b, 4); c.addOctet(&b, 5); c.addOctet(&b, 6);
        CHECK(c.appendMsg(&a, &b));
        CHECK((written(a) == V{1, 2, 3, 4, 5, 6}));
        CHECK(throws101([&] { c.appendMsg(&a, &b); }));
    }

    // --- cdr_primitive_serializer ---
    CHECK(DEFAULT_ENDIAN == LITTLEEND);  // defaultEndian_is_little (x86-64 host)
    {  // addData_isSome_iff, addData_wPos, addData_overflow, addData_bind
        CDRMessage_t m;
        c.initCDRMsg(&m, 5);
        V ab{1, 2}, cd{3, 4, 5};
        c.addData(&m, ab.data(), 2);
        CHECK(m.w_pos == 2);
        c.addData(&m, cd.data(), 3);
        CDRMessage_t n;
        c.initCDRMsg(&n, 5);
        V all{1, 2, 3, 4, 5};
        c.addData(&n, all.data(), 5);
        CHECK(written(m) == written(n));
        bool caught = false;
        try { c.addOctet(&m, 9); } catch (const CDRMessageError& e) { caught = e.code() == 101; }
        CHECK(caught);
        CHECK(m.w_pos == 5);
    }
    {  // addDataReversed_eq
        CDRMessage_t m;
        c.initCDRMsg(&m, 3);
        V d{1, 2, 3};
        c.addDataReversed(&m, d.data(), 3);
        CHECK((written(m) == V{3, 2, 1}));
        CHECK(throws101([&] { c.addDataReversed(&m, d.data(), 1); }));
    }
    {  // encOctet, encUshort_little/big, orient_default/other, encUshort_mod
        CDRMessage_t l, b;
        l.msg_endian = LITTLEEND; b.msg_endian = BIGEND;
        c.initCDRMsg(&l); c.initCDRMsg(&b);
        c.addOctet(&l, 0xAB);
        c.addUshort(&l, 0x1234); c.addUshort(&b, 0x1234);
        CHECK((written(l) == V{0xAB, 0x34, 0x12}));
        CHECK((written(b) == V{0x12, 0x34}));
        CDRMessage_t w; c.initCDRMsg(&w);
        c.addUshort(&w, static_cast<std::uint16_t>(65536 + 5));
        CHECK((written(w) == V{0, 5}));
    }
    {  // encLong_big_rev, encULong_big_rev, encLongLong_big_rev
        CDRMessage_t l, b;
        l.msg_endian = LITTLEEND; b.msg_endian = BIGEND;
        c.initCDRMsg(&l); c.initCDRMsg(&b);
        c.addLong(&l, -2); c.addLong(&b, -2);
        CHECK((written(l) == V{0xFE, 0xFF, 0xFF, 0xFF}));
        CHECK((written(b) == V{0xFF, 0xFF, 0xFF, 0xFE}));
        c.initCDRMsg(&l); c.initCDRMsg(&b);
        c.addULong(&l, 0x01020304u); c.addULong(&b, 0x01020304u);
        CHECK((written(l) == V{4, 3, 2, 1}) && (written(b) == V{1, 2, 3, 4}));
        c.initCDRMsg(&l); c.initCDRMsg(&b);
        c.addLongLong(&l, 0x0102030405060708LL); c.addLongLong(&b, 0x0102030405060708LL);
        CHECK((written(l) == V{8, 7, 6, 5, 4, 3, 2, 1}) && (written(b) == V{1, 2, 3, 4, 5, 6, 7, 8}));
    }
    {  // encEntityId_big, encEntityId_little_rev
        EntityId_t id; id.entityKey = {1, 2, 3}; id.entityKind = 0xC7;
        CDRMessage_t l, b;
        l.msg_endian = LITTLEEND; b.msg_endian = BIGEND;
        c.initCDRMsg(&l); c.initCDRMsg(&b);
        c.addEntityId(&b, &id); c.addEntityId(&l, &id);
        CHECK((written(b) == V{1, 2, 3, 0xC7}));
        CHECK((written(l) == V{0xC7, 3, 2, 1}));
    }
    {  // encParameter_length, encParameter_big
        Parameter_t p; p.parameterId = 0x0015; p.value = {1, 2, 3};
        CDRMessage_t l, b;
        l.msg_endian = LITTLEEND; b.msg_endian = BIGEND;
        c.initCDRMsg(&l); c.initCDRMsg(&b);
        c.addParameter(&l, &p); c.addParameter(&b, &p);
        CHECK(l.w_pos == 4 + 3 && b.w_pos == 4 + 3);
        CHECK((written(l) == V{0x15, 0, 3, 0, 1, 2, 3}));
        CHECK((written(b) == V{0, 0x15, 0, 3, 3, 2, 1}));
        CHECK(PID_SENTINEL == 1);
    }
    {  // encSeqNum_split, to64_eq, encSeqNumSet_ignores_bitmap
        SequenceNumber_t sn; sn.high = 1; sn.low = 2;
        CHECK(sn.to64long() == 4294967296LL + 2);
        CDRMessage_t b; b.msg_endian = BIGEND; c.initCDRMsg(&b);
        c.addSequenceNumber(&b, &sn);
        CHECK((written(b) == V{0, 0, 0, 1, 0, 0, 0, 2}));
        SequenceNumberSet_t s1, s2;
        s1.base = sn; s2.base = sn; s2.bitmap = {true, false, true};
        CDRMessage_t x, y; c.initCDRMsg(&x); c.initCDRMsg(&y);
        c.addSequenceNumberSet(&x, &s1); c.addSequenceNumberSet(&y, &s2);
        CHECK(x.w_pos == 8 && written(x) == written(y));
    }
    {  // headerBytes_magic, createHeader_ok, createHeader_full
        Header_t h; h.vendorId = {0x01, 0x0F};
        for (int i = 0; i < 12; ++i) h.guidPrefix[i] = static_cast<std::uint8_t>(i + 1);
        CDRMessage_t m;
        CHECK(c.createHeader(&m, &h));
        V got = written(m);
        CHECK(m.w_pos == 20 && m.max_size == 20);
        CHECK((V(got.begin(), got.begin() + 8) == V{'R', 'T', 'P', 'S', 2, 1, 0x01, 0x0F}));
        CHECK(got[8] == 1 && got[19] == 12);
        CHECK(throws101([&] { c.addOctet(&m, 0); }));
    }
    {  // BIT_out, flagsOctet_lt
        SubmessageFlags f{}; f.fill(true);
        CHECK(flagsOctet(f) == 0xFF);
        SubmessageFlags g{}; g[0] = true; g[6] = true;
        CHECK(flagsOctet(g) == 0x41);
    }
    {  // createSubmessageHeader_ok
        SubmessageHeader_t sh; sh.submessageId = 0x15; sh.flags[0] = true;
        CDRMessage_t b; b.msg_endian = BIGEND;
        CHECK(c.createSubmessageHeader(&b, &sh, 0x0102));
        CHECK(b.max_size == 4 && (written(b) == V{0x15, 0x01, 0x01, 0x02}));
        CDRMessage_t l; l.msg_endian = LITTLEEND;
        c.createSubmessageHeader(&l, &sh, 0x0102);
        CHECK((written(l) == V{0x15, 0x01, 0x02, 0x01}));
    }

    // --- acknack_submessage_encoder ---
    {
        SubmsgAcknack_t a;
        a.flags[0] = true;  // an_endian_set -> BIGEND body
        a.endiannessFlag = true; a.finalFlag = true;
        a.readerId.entityKey = {0, 0, 1}; a.readerId.entityKind = 0x04;
        a.writerId.entityKey = {0, 0, 1}; a.writerId.entityKind = 0x03;
        a.readerSNState.base.low = 5;
        a.readerSNState.bitmap = {true};
        a.count = 7;
        CDRMessage_t sub;
        CHECK(c.createSubmessageAcknack(&sub, &a));
        V s = written(sub);
        CHECK(s.size() == 24);                        // header + anBody_length 20
        CHECK(s[0] == ACKNACK);                       // an_kind_octet
        CHECK(s[1] == 0xC0);                          // an_flagsOctet
        CHECK(s[2] == 0 && s[3] == 20);               // length in body endian
        CHECK(!a.flags[0]);                           // an_flag0_cleared
        CHECK((V(s.begin() + 4, s.begin() + 8) == V{0, 0, 1, 0x04}));    // readerId first
        CHECK((V(s.begin() + 8, s.begin() + 12) == V{0, 0, 1, 0x03}));   // writerId
        CHECK((V(s.begin() + 12, s.begin() + 20) == V{0, 0, 0, 0, 0, 0, 0, 5}));  // base only
        CHECK((V(s.begin() + 20, s.begin() + 24) == V{0, 0, 0, 7}));     // count

        SubmsgAcknack_t b = a;  // an_endian_clear -> LITTLEEND body
        b.flags = SubmessageFlags{};
        b.endiannessFlag = false; b.finalFlag = false;
        b.submessageId = 0x2A;
        CDRMessage_t sub2;
        CHECK(c.createSubmessageAcknack(&sub2, &b));
        V t = written(sub2);
        CHECK(t[0] == 0x2A && t[1] == 0x00 && t[2] == 20 && t[3] == 0);
        CHECK((V(t.begin() + 4, t.begin() + 8) == V{0x04, 1, 0, 0}));

        SubmsgAcknack_t d = a;  // anBody_ignores_bitmap
        d.flags[0] = true;
        d.readerSNState.bitmap = {false, true, true, true};
        SubmsgAcknack_t e = a; e.flags[0] = true;
        CDRMessage_t m1, m2;
        c.createSubmessageAcknack(&m1, &d); c.createSubmessageAcknack(&m2, &e);
        CHECK(written(m1) == written(m2));

        std::array<std::uint8_t, 12> prefix{};
        prefix[0] = 0xAA;
        SubmsgAcknack_t f = a; f.flags[0] = true;
        CDRMessage_t full;
        CHECK(c.createMessageAcknack(&full, prefix, &f));    // an_intended_length
        V w = written(full);
        CHECK(w.size() == 44);
        CHECK(w[0] == 'R' && w[4] == 2 && w[5] == 1 && w[8] == 0xAA);
        CHECK(w[20] == ACKNACK);
    }

    if (failures) { std::fprintf(stderr, "cdr_message_creator_test: %d of %d checks failed\n", failures, checks); return 1; }
    std::printf("cdr_message_creator_test: all %d checks passed\n", checks);
    return 0;
}

static bool throws101(const std::function<void()>& f) {
    try { f(); } catch (const CDRMessageError& e) { return e.code() == ERR_CDRMESSAGE_BUFFER_FULL; }
    return false;
}


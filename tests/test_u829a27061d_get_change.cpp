// unit u829a27061d — get_change: one check per theorem of § get_change.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static CacheChange_t ch(int64_t n, uint8_t tag = 0) {
    CacheChange_t c; c.sequenceNumber = make_seq_num(n); c.serializedPayload = {tag}; return c;
}

int main() {
    CacheChange_t out = ch(-1, 0xEE);
    // getChange_nil
    HistoryCache e(4);
    CHECK(!e.get_change(make_seq_num(0), &out));
    CHECK(to_int64(out.sequenceNumber) == -1 && out.serializedPayload[0] == 0xEE);
    HistoryCache h(5);
    h.add_change(ch(3, 1));
    h.add_change(ch(8, 2));
    h.add_change(ch(3, 3));
    h.add_change(ch((int64_t(1) << 32) + 3, 4));
    // getChange_some_iff
    CHECK(h.get_change(make_seq_num(8), &out));
    // getChange_correct
    CHECK(to_int64(out.sequenceNumber) == 8);
    // getChange_mem
    CHECK(out.serializedPayload.size() == 1 && out.serializedPayload[0] == 2);
    // first-match linear scan
    CHECK(h.get_change(make_seq_num(3), &out) && out.serializedPayload[0] == 1);
    // equality compares both words
    CHECK(h.get_change(make_seq_num((int64_t(1) << 32) + 3), &out) && out.serializedPayload[0] == 4);
    // getChange_none_iff
    out = ch(-1, 0xEE);
    CHECK(!h.get_change(make_seq_num(5), &out));
    CHECK(to_int64(out.sequenceNumber) == -1 && out.serializedPayload[0] == 0xEE);
    CHECK(h.changes.size() == 4);
    DONE();
}

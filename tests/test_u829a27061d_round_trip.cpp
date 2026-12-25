// unit u829a27061d — § Round-trip and the Cache.wf invariant across operations.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static CacheChange_t ch(int64_t n, uint8_t tag = 0) {
    CacheChange_t c; c.sequenceNumber = make_seq_num(n); c.serializedPayload = {tag}; return c;
}

int main() {
    // getChange_singleton / addChange_empty_then_getChange
    for (std::size_t cap : {1u, 2u, 50u}) {
        HistoryCache h(cap);
        CacheChange_t c = ch(123, 9), out;
        CHECK(h.add_change(c));
        CHECK(h.get_change(c.sequenceNumber, &out));
        CHECK(seq_eq(out.sequenceNumber, c.sequenceNumber) && out.serializedPayload == c.serializedPayload);
    }
    // addChange_then_mem
    HistoryCache m(4);
    for (int64_t n : {10, 20, 30}) {
        CacheChange_t out;
        CHECK(m.add_change(ch(n)));
        CHECK(m.get_change(make_seq_num(n), &out) && to_int64(out.sequenceNumber) == n);
    }
    // Cache.wf across mixed add/remove
    HistoryCache w(3);
    bool wf = true;
    for (int i = 0; i < 40; ++i) {
        if (i % 3 == 2) w.remove_change(make_seq_num(i - 1));
        else w.add_change(ch(i));
        wf = wf && w.changes.size() <= w.get_capacity();
    }
    CHECK(wf);
    HistoryCache r(3);
    r.add_change(ch(1)); r.add_change(ch(2)); r.add_change(ch(3));
    CacheChange_t out;
    CHECK(r.remove_change(make_seq_num(2)));
    CHECK(!r.get_change(make_seq_num(2), &out));
    CHECK(r.get_change(make_seq_num(1), &out) && r.get_change(make_seq_num(3), &out));
    DONE();
}

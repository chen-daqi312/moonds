// unit u829a27061d — updateMaxMinSeqNum: one check per theorem of § updateMaxMinSeqNum.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static CacheChange_t ch(int64_t n) { CacheChange_t c; c.sequenceNumber = make_seq_num(n); return c; }

int main() {
    // listMinMax_singleton
    HistoryCache s(2);
    s.add_change(ch(42));
    s.updateMaxMinSeqNum();
    CHECK(to_int64(s.get_seq_num_min()) == 42 && to_int64(s.get_seq_num_max()) == 42);
    HistoryCache h(6);
    for (int64_t n : {7, 3, 11, -2, 5}) h.add_change(ch(n));
    CHECK(to_int64(h.get_seq_num_max()) == 5);
    h.updateMaxMinSeqNum();
    CHECK(to_int64(h.get_seq_num_min()) == -2);
    CHECK(to_int64(h.get_seq_num_max()) == 11);
    // listMinMax_min_le_max
    CHECK(to_int64(h.get_seq_num_min()) <= to_int64(h.get_seq_num_max()));
    // ordering of high * 2^32 + low
    HistoryCache w(3);
    w.add_change(ch(0xFFFFFFFFll));
    w.add_change(ch(int64_t(1) << 32));
    w.add_change(ch(-(int64_t(1) << 32)));
    w.updateMaxMinSeqNum();
    CHECK(to_int64(w.get_seq_num_max()) == (int64_t(1) << 32));
    CHECK(to_int64(w.get_seq_num_min()) == -(int64_t(1) << 32));
    // listMinMax_nonempty_iff: empty list → fields kept
    HistoryCache e(2);
    e.updateMaxMinSeqNum();
    CHECK(to_int64(e.get_seq_num_min()) == 0 && to_int64(e.get_seq_num_max()) == 0);
    CHECK(h.changes.size() == 5 && to_int64(h.changes[0].sequenceNumber) == 7);
    DONE();
}

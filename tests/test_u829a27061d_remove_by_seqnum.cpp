// unit u829a27061d — remove_change(SequenceNumber_t): one check per theorem of § remove_change.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static CacheChange_t ch(int64_t n, uint8_t tag = 0) {
    CacheChange_t c; c.sequenceNumber = make_seq_num(n); c.data = {tag}; return c;
}

int main() {
    // removeFirst_nil
    HistoryCache e(2);
    CHECK(!e.remove_change(make_seq_num(1)));
    CHECK(e.changes.empty() && to_int64(e.get_seq_num_min()) == 0 && to_int64(e.get_seq_num_max()) == 0);
    HistoryCache h(6);
    // duplicates can only be seeded directly: add_change refuses a sequence number already stored
    h.changes = {ch(4, 1), ch(9, 2), ch(4, 3), ch(1, 4), ch(6, 5)};
    // removeFirst_length
    CHECK(h.remove_change(make_seq_num(4)));
    CHECK(h.changes.size() == 4);
    // first match only, order kept
    CHECK(to_int64(h.changes[0].sequenceNumber) == 9 && h.changes[1].data[0] == 3);
    CHECK(to_int64(h.changes[2].sequenceNumber) == 1 && to_int64(h.changes[3].sequenceNumber) == 6);
    // min/max recomputed
    CHECK(to_int64(h.get_seq_num_min()) == 1 && to_int64(h.get_seq_num_max()) == 9);
    CHECK(h.remove_change(make_seq_num(9)));
    CHECK(to_int64(h.get_seq_num_max()) == 6);
    // removeFirst_none_iff
    CHECK(!h.remove_change(make_seq_num(77)));
    CHECK(h.changes.size() == 3);
    CHECK(to_int64(h.get_seq_num_min()) == 1 && to_int64(h.get_seq_num_max()) == 6);
    HistoryCache f(1);
    f.add_change(ch(2));
    CHECK(!f.add_change(ch(3)));
    // removing the last entry: the rescan reads nothing on empty
    CHECK(f.remove_change(make_seq_num(2)) && f.changes.empty());
    CHECK(f.add_change(ch(3)) && f.changes.size() == 1);
    DONE();
}

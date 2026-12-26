// unit u829a27061d — get_seq_num_min / get_seq_num_max are pure projections of minS / maxS.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

struct Probe : HistoryCache {
    explicit Probe(std::size_t c) : HistoryCache(c) {}
    void set(int64_t mn, int64_t mx) { minSeqNum = make_seq_num(mn); maxSeqNum = make_seq_num(mx); }
};

int main() {
    Probe p(4);
    CHECK(to_int64(p.get_seq_num_min()) == 0 && to_int64(p.get_seq_num_max()) == 0);
    // "getSeqNumMin_proj": the getter returns exactly the field, whatever it holds
    p.set(-5, (int64_t(1) << 33) + 7);
    CHECK(to_int64(p.get_seq_num_min()) == -5);
    CHECK(to_int64(p.get_seq_num_max()) == (int64_t(1) << 33) + 7);
    // "getSeqNumMax_proj": reading has no effect
    CHECK(seq_eq(p.get_seq_num_max(), p.get_seq_num_max()));
    CHECK(seq_eq(p.get_seq_num_min(), p.get_seq_num_min()));
    CHECK(p.changes.empty());
    // "SeqNum := Int, high * 2^32 + low": the projection keeps both words
    SequenceNumber_t m = p.get_seq_num_max();
    CHECK(m.high == 2 && m.low == 7u);
    DONE();
}

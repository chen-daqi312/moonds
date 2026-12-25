// unit u829a27061d — add_change: one check per theorem of § add_change.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static CacheChange_t ch(int64_t n) { CacheChange_t c; c.sequenceNumber = make_seq_num(n); return c; }
static bool has(const HistoryCache& h, int64_t n) {
    for (const auto& c : h.changes) if (to_int64(c.sequenceNumber) == n) return true;
    return false;
}

int main() {
    HistoryCache h(3);
    // addChange_some_iff_room
    CHECK(h.add_change(ch(10)));
    // addChange_succ_length
    CHECK(h.changes.size() == 1);
    // addChange_mem
    CHECK(has(h, 10) && to_int64(h.changes.back().sequenceNumber) == 10);
    // addChange_maxS (even when smaller than the old max)
    CHECK(to_int64(h.get_seq_num_max()) == 10);
    CHECK(h.add_change(ch(4)));
    CHECK(to_int64(h.get_seq_num_max()) == 4);
    // add_change only sets maxSeqNum
    CHECK(to_int64(h.get_seq_num_min()) == 0);
    // addChange_prior_preserved, insertion order kept
    CHECK(has(h, 10) && to_int64(h.changes[0].sequenceNumber) == 10 && to_int64(h.changes[1].sequenceNumber) == 4);
    CHECK(h.add_change(ch(7)));
    // addChange_wf
    CHECK(h.changes.size() <= h.get_capacity());
    // addChange_none_iff_full: false and unchanged
    CHECK(h.changes.size() == 3);
    CHECK(!h.add_change(ch(99)));
    CHECK(h.changes.size() == 3 && !has(h, 99));
    CHECK(to_int64(h.get_seq_num_max()) == 7);
    HistoryCache z(0);
    CHECK(!z.add_change(ch(1)) && z.changes.empty() && to_int64(z.get_seq_num_max()) == 0);
    HistoryCache p(1);
    CacheChange_t c = ch(5); c.serializedPayload = {1, 2, 3};
    CHECK(p.add_change(c) && p.changes[0].serializedPayload.size() == 3 && p.changes[0].serializedPayload[2] == 3);
    DONE();
}

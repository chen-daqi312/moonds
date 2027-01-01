// Unit ubf7365a761, HistoryCache.lean: add_change returns false without modifying a full cache; otherwise it
// appends, sets maxSeqNum to the new change's number and, for a STATELESS writer, calls unsent_change_add(sn).
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(2);
    CHECK(c.add_change(chg(5)));
    CHECK(val(c.get_seq_num_max()) == 5);
    CHECK(c.add_change(chg(2)));
    CHECK(val(c.get_seq_num_max()) == 2);  // set to the new change's number
    CHECK(!c.add_change(chg(9)));          // size == capacity
    CHECK(c.changes.size() == 2u && val(c.changes[0].sequenceNumber) == 5 && val(c.changes[1].sequenceNumber) == 2);
    CHECK(val(c.get_seq_num_max()) == 2);
    std::vector<Sent> out;
    StatelessWriter* w = makeWriter(10, out);
    CHECK(w->stateKind == STATELESS);
    CHECK(w->reader_locator_add(loc(7400), false));
    CHECK(out.empty());
    CHECK(w->writer_cache.add_change(chg(1)));
    // unsent_change_add(1) queued the change for the reader locator and, in push mode, sent it at once.
    CHECK(out.size() == 1u && out[0].port == 7400u);
    CHECK(w->reader_locators.size() == 1u && w->reader_locators[0].unsent_changes.empty());
    CHECK(!w->writer_cache.add_change(chg(1)));  // refused: not notified again
    CHECK(out.size() == 1u);
    // The writer's stateKind decides: once it is not STATELESS nothing is sent.
    w->stateKind = STATEFUL;
    CHECK(w->writer_cache.add_change(chg(2)));
    CHECK(out.size() == 1u);
    delete w;
    return done("H2 add_change");
}

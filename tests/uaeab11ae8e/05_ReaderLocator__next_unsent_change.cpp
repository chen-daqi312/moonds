// Row: ReaderLocator.cpp ReaderLocator::next_unsent_change. Same selection as the requested list, on the unsent
// list, and the two lists never interfere.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    ReaderLocator rl(loc(1), false);
    const CacheChange_t* caller = nullptr;
    CacheChange_t out;
    CHECK(!rl.next_unsent_change(caller) && caller == nullptr);         // next_empty / next_empty_no_pointer
    CHECK(!rl.next_unsent_change(out));
    rl.unsent_changes = {chg(8), chg(1), chg(4)};
    rl.requested_changes = {chg(100)};
    CHECK(rl.next_unsent_change(caller) && caller == nullptr);          // next_nonempty, caller_pointer_unchanged
    CHECK(rl.unsent_changes.size() == 3 && rl.requested_changes.size() == 1);
    CHECK(ReaderLocator::select_next_change(rl.unsent_changes) == &rl.unsent_changes[1]);
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 1);
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 4);
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 8);
    CHECK(!rl.next_unsent_change(out) && rl.unsent_changes.empty());    // next_true_iff: false once empty
    CHECK(rl.requested_changes.size() == 1);
    return done("05_ReaderLocator__next_unsent_change");
}

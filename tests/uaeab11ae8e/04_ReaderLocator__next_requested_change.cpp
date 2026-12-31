// Row: ReaderLocator.cpp ReaderLocator::next_requested_change. next_empty, next_nonempty, next_true_iff,
// next_empty_no_pointer, caller_pointer_unchanged, scan_some_ne, scan_none, scan_singleton.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    ReaderLocator rl(loc(1), false);
    const CacheChange_t* caller = nullptr;
    CHECK(!rl.next_requested_change(caller) && caller == nullptr);      // next_empty / next_empty_no_pointer
    CacheChange_t out;
    CHECK(!rl.next_requested_change(out));
    rl.requested_changes = {chg(5), chg(2), chg(9)};
    CHECK(rl.next_requested_change(caller));                            // next_nonempty / next_true_iff
    CHECK(caller == nullptr);                                           // caller_pointer_unchanged (by value)
    CHECK(rl.requested_changes.size() == 3);                            // the reference form removes nothing
    // scan_*: strictly smaller moves the result; a minimal first element or a singleton leaves it null
    CHECK(ReaderLocator::select_next_change(rl.requested_changes) == &rl.requested_changes[1]);
    std::vector<CacheChange_t> single{chg(4)};
    CHECK(ReaderLocator::select_next_change(single) == nullptr);
    std::vector<CacheChange_t> asc{chg(1), chg(2), chg(3)};
    CHECK(ReaderLocator::select_next_change(asc) == nullptr);
    std::vector<CacheChange_t> tie{chg(6), chg(2), chg(2)};
    CHECK(ReaderLocator::select_next_change(tie) == &tie[1]);           // once set it stays set (scan_some_ne)
    // the by-reference form takes the lowest sequence number out
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 2 && rl.requested_changes.size() == 2);
    return done("04_ReaderLocator__next_requested_change");
}

// Row: ReaderLocator.cpp ReaderLocator::next_requested_change.
// false on an empty list, true otherwise; the scan starts at the first element and moves only on a strictly
// smaller sequence number; the pointer is passed by value, so the caller never sees the assignment.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    ReaderLocator rl(loc(1), false);
    const CacheChange_t* p = nullptr;
    CHECK(!rl.next_requested_change(p) && p == nullptr);
    rl.requested_changes = {chg(5), chg(3), chg(3), chg(8)};
    CHECK(rl.next_requested_change(p) && p == nullptr);               // true, caller's pointer unchanged
    CHECK(rl.requested_changes.size() == 4);                          // the list is not modified
    const CacheChange_t* sel = ReaderLocator::select_next_change(rl.requested_changes);
    CHECK(sel == &rl.requested_changes[1]);                           // first strictly smaller; the equal 3 later is skipped
    rl.requested_changes = {chg(2), chg(4)};
    CHECK(ReaderLocator::select_next_change(rl.requested_changes) == nullptr);   // first already minimal
    CHECK(rl.next_requested_change(p));
    return done("15_ReaderLocator__next_requested_change");
}

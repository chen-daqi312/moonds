// Row: ReaderLocator.cpp ReaderLocator::requested_changes_set. Clears the list, then pushes one entry per requested
// sequence number, even when the history has no such change.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(4);
    CacheChange_t c = chg(2); c.data = {9};
    h.add_change(c);
    ReaderLocator rl(loc(1), false);
    rl.requested_changes = {chg(40), chg(41)};
    CHECK(rl.requested_changes_set({sn(2), sn(77), sn(2)}, h));
    CHECK(rl.requested_changes.size() == 3);                          // old entries gone, one per number
    CHECK(rl.requested_changes[0].data == Bytes{9});                  // taken from the history
    CHECK(val(rl.requested_changes[1].sequenceNumber) == 77 && rl.requested_changes[1].data.empty());   // absent: pushed anyway
    CHECK(val(rl.requested_changes[2].sequenceNumber) == 2);
    CHECK(!rl.requested_changes_set({}, h) && rl.requested_changes.empty());
    return done("19_ReaderLocator__requested_changes_set");
}

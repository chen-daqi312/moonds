// Row: ReaderLocator.cpp ReaderLocator::requested_changes_set. set_requested_content, set_requested_length,
// set_requested_forgets_old, set_requested_keeps_rest.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    HistoryCache cache(4);
    CacheChange_t held = chg(2);
    held.data = {0xAB};
    cache.add_change(held);
    ReaderLocator rl(loc(3), false);
    rl.requested_changes = {chg(50), chg(51), chg(52)};                 // old content is irrelevant
    rl.unsent_changes = {chg(9)};
    CHECK(rl.requested_changes_set({sn(2), sn(7)}, cache));
    CHECK(rl.requested_changes.size() == 2);                            // set_requested_length
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 2);        // set_requested_content, in order
    CHECK(rl.requested_changes[0].data.size() == 1 && rl.requested_changes[0].data[0] == 0xAB);  // taken from history
    CHECK(toInt64(rl.requested_changes[1].sequenceNumber) == 7);        // not in history: still one entry
    CHECK(rl.unsent_changes.size() == 1 && rl.locator == loc(3));       // set_requested_keeps_rest
    CHECK(!rl.requested_changes_set({}, cache) && rl.requested_changes.empty());  // empty set clears, returns false
    return done("08_ReaderLocator__requested_changes_set");
}

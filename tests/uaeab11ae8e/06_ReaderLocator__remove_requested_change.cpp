// Row: ReaderLocator.cpp ReaderLocator::remove_requested_change. remove_empty, remove_head,
// remove_false_unchanged, remove_true_shrinks, remove_absent_false (on the requested list only).
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_requested_change(sn(1)));                          // remove_empty
    rl.requested_changes = {chg(3), chg(4), chg(3), chg(5)};
    rl.unsent_changes = {chg(3)};
    CHECK(rl.remove_requested_change(sn(3)));                           // remove_head: first match goes
    CHECK(rl.requested_changes.size() == 3);                            // remove_true_shrinks
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 4 && toInt64(rl.requested_changes[1].sequenceNumber) == 3);
    CHECK(!rl.remove_requested_change(sn(99)));                         // remove_absent_false
    CHECK(rl.requested_changes.size() == 3 && toInt64(rl.requested_changes[2].sequenceNumber) == 5);  // remove_false_unchanged
    CHECK(rl.unsent_changes.size() == 1);                               // the other list is untouched
    return done("06_ReaderLocator__remove_requested_change");
}

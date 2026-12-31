// Row: ReaderLocator.cpp ReaderLocator::remove_unsent_change. Same erase-first-match contract on the unsent list.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_unsent_change(sn(1)));                             // remove_empty
    rl.unsent_changes = {chg(2), chg(7), chg(2)};
    rl.requested_changes = {chg(7)};
    CHECK(rl.remove_unsent_change(sn(7)) && rl.unsent_changes.size() == 2);   // remove_true_shrinks
    CHECK(toInt64(rl.unsent_changes[0].sequenceNumber) == 2 && toInt64(rl.unsent_changes[1].sequenceNumber) == 2);
    CHECK(!rl.remove_unsent_change(sn(7)) && rl.unsent_changes.size() == 2);  // absent: false, unchanged
    CHECK(rl.remove_unsent_change(sn(2)) && rl.unsent_changes.size() == 1);   // only the first match is erased
    CHECK(rl.requested_changes.size() == 1);                            // the other list is untouched
    return done("07_ReaderLocator__remove_unsent_change");
}

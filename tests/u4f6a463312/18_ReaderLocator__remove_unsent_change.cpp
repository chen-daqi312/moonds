// Row: ReaderLocator.cpp ReaderLocator::remove_unsent_change. Erases the first equal entry -> true; absent -> false.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_unsent_change(sn(1)));
    rl.unsent_changes = {chg(2), chg(5), chg(5)};
    rl.requested_changes = {chg(5)};
    CHECK(rl.remove_unsent_change(sn(5)) && rl.unsent_changes.size() == 2);
    CHECK(val(rl.unsent_changes[0].sequenceNumber) == 2 && val(rl.unsent_changes[1].sequenceNumber) == 5);
    CHECK(rl.requested_changes.size() == 1);
    CHECK(!rl.remove_unsent_change(sn(8)) && rl.unsent_changes.size() == 2);
    return done("18_ReaderLocator__remove_unsent_change");
}

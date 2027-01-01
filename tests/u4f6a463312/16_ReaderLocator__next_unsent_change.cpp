// Row: ReaderLocator.cpp ReaderLocator::next_unsent_change. The same selection on the unsent list.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    ReaderLocator rl(loc(1), false);
    const CacheChange_t* p = nullptr;
    CHECK(!rl.next_unsent_change(p));
    rl.unsent_changes = {chg(9), chg(1), chg(4)};
    rl.requested_changes = {chg(0)};
    CHECK(rl.next_unsent_change(p) && p == nullptr && rl.unsent_changes.size() == 3);
    CHECK(ReaderLocator::select_next_change(rl.unsent_changes) == &rl.unsent_changes[1]);
    rl.unsent_changes = {chg(7)};
    CHECK(rl.next_unsent_change(p) && ReaderLocator::select_next_change(rl.unsent_changes) == nullptr);
    rl.unsent_changes.clear();
    CHECK(!rl.next_unsent_change(p));                                 // the requested list does not count
    return done("16_ReaderLocator__next_unsent_change");
}

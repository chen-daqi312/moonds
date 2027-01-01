// Row: ReaderLocator.cpp ReaderLocator::remove_requested_change. Erases the first equal entry -> true; absent -> false.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_requested_change(sn(1)));
    CacheChange_t a = chg(3); a.data = {1}; CacheChange_t b = chg(3); b.data = {2};
    rl.requested_changes = {chg(1), a, b};
    rl.unsent_changes = {chg(3)};
    CHECK(rl.remove_requested_change(sn(3)));
    CHECK(rl.requested_changes.size() == 2 && rl.requested_changes[1].data == Bytes{2});   // only the first match
    CHECK(rl.unsent_changes.size() == 1);
    CHECK(!rl.remove_requested_change(sn(9)) && rl.requested_changes.size() == 2);
    return done("17_ReaderLocator__remove_requested_change");
}

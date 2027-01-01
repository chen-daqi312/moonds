// Row: ReaderLocator.h ReaderLocator -> ReaderLocator.hpp ReaderLocator (type).
// The per-locator bookkeeping of a stateless writer: a locator, the inline-QoS flag, requested and unsent lists.
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::is_class<ReaderLocator>::value, "ReaderLocator is a class type");
static_assert(std::is_same<decltype(ReaderLocator::locator), Locator_t>::value, "its locator");
static_assert(std::is_same<decltype(ReaderLocator::expectsInlineQos), bool>::value, "inline-QoS flag");
static_assert(std::is_same<decltype(ReaderLocator::requested_changes), std::vector<CacheChange_t>>::value, "requested list");
static_assert(std::is_same<decltype(ReaderLocator::unsent_changes), std::vector<CacheChange_t>>::value, "unsent list");
int main() {
    ReaderLocator rl(loc(7), true);
    rl.unsent_changes = {chg(4), chg(2)};
    rl.requested_changes = {chg(8)};
    CHECK(rl.remove_unsent_change(sn(4)) && rl.unsent_changes.size() == 1);   // the two lists are independent
    CHECK(rl.requested_changes.size() == 1);
    return done("04_ReaderLocator");
}

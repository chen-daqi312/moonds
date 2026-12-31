// Row: ReaderLocator.h ReaderLocator -> ReaderLocator.hpp ReaderLocator (type). The type carries the locator,
// the inline-QoS flag and the two change lists (requested and unsent) that ReaderLocator.lean's RL state names.
#include <type_traits>
#include "uaeab11ae8e/common.hpp"
using namespace ua;

static_assert(std::is_class<ReaderLocator>::value, "ReaderLocator is a class type");
static_assert(std::is_same<decltype(ReaderLocator::locator), Locator_t>::value, "locator field");
static_assert(std::is_same<decltype(ReaderLocator::expectsInlineQos), bool>::value, "expectsInlineQos field");
static_assert(std::is_same<decltype(ReaderLocator::requested_changes), std::vector<CacheChange_t>>::value, "requested list");
static_assert(std::is_same<decltype(ReaderLocator::unsent_changes), std::vector<CacheChange_t>>::value, "unsent list");

int main() {
    ReaderLocator rl(loc(7400), true);
    // the four fields are independently writable state
    rl.requested_changes.push_back(chg(1));
    rl.unsent_changes.push_back(chg(2));
    rl.unsent_changes.push_back(chg(3));
    CHECK(rl.locator == loc(7400));
    CHECK(rl.expectsInlineQos);
    CHECK(rl.requested_changes.size() == 1 && toInt64(rl.requested_changes[0].sequenceNumber) == 1);
    CHECK(rl.unsent_changes.size() == 2 && toInt64(rl.unsent_changes[1].sequenceNumber) == 3);
    return done("01_ReaderLocator");
}

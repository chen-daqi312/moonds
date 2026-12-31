// Row: ReaderLocator.cpp ReaderLocator::~ReaderLocator. Destroying a locator releases its change lists and
// touches nothing else: a copy made earlier stays intact.
#include <type_traits>
#include "uaeab11ae8e/common.hpp"
using namespace ua;

static_assert(std::is_nothrow_destructible<ReaderLocator>::value, "destructor must not throw");

int main() {
    ReaderLocator copy(loc(1), false);
    {
        ReaderLocator* heap = new ReaderLocator(loc(1), true);
        heap->requested_changes = {chg(1), chg(2)};
        heap->unsent_changes = {chg(3)};
        copy = *heap;                                                   // value members: a deep copy
        delete heap;
    }
    CHECK(copy.expectsInlineQos && copy.requested_changes.size() == 2 && copy.unsent_changes.size() == 1);
    CHECK(toInt64(copy.unsent_changes[0].sequenceNumber) == 3);
    {
        ReaderLocator scoped(loc(2), false);
        scoped.unsent_changes = {chg(4), chg(5)};
    }                                                                   // scope exit destroys it quietly
    return done("09_ReaderLocator__dtor_ReaderLocator");
}

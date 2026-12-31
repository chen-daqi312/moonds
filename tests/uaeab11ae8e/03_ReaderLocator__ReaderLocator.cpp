// Row: ReaderLocator.cpp ReaderLocator::ReaderLocator. create_locator, create_expects, create_requested_empty,
// create_unsent_empty: the constructor stores the locator and the QoS flag; both lists start empty.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    for (bool q : {false, true}) {
        ReaderLocator rl(loc(1234), q);
        CHECK(rl.locator == loc(1234));            // create_locator
        CHECK(rl.expectsInlineQos == q);           // create_expects
        CHECK(rl.requested_changes.empty());       // create_requested_empty
        CHECK(rl.unsent_changes.empty());          // create_unsent_empty
    }
    ReaderLocator other(loc(1), false);
    CHECK(!(other.locator == loc(1234)));          // each locator keeps its own value
    return done("03_ReaderLocator__ReaderLocator");
}

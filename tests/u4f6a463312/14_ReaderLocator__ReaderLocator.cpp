// Row: ReaderLocator.cpp ReaderLocator::ReaderLocator. Stores the locator and the inline-QoS flag; both lists empty.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    ReaderLocator a(loc(11), true);
    CHECK(a.locator == loc(11) && a.expectsInlineQos);
    CHECK(a.requested_changes.empty() && a.unsent_changes.empty());
    ReaderLocator b(loc(12), false);
    CHECK(b.locator.port == 12 && !b.expectsInlineQos && b.requested_changes.empty() && b.unsent_changes.empty());
    return done("14_ReaderLocator__ReaderLocator");
}

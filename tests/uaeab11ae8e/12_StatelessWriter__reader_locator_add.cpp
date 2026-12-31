// Row: StatelessWriter.cpp StatelessWriter::reader_locator_add. addLocator_dup, addLocator_new,
// addLocator_queues_cache, addLocator_unique, addLocator_keeps.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(4, s);
    w->writer_cache.changes = {chg(1), chg(2)};
    CHECK(w->reader_locator_add(loc(10), false));                       // addLocator_new: one more locator
    CHECK(w->reader_locators.size() == 1);
    const std::vector<CacheChange_t>& q = w->reader_locators[0].unsent_changes;
    CHECK(q.size() == 2 && toInt64(q[0].sequenceNumber) == 1 && toInt64(q[1].sequenceNumber) == 2);  // queues_cache
    CHECK(!w->reader_locator_add(loc(10), true));                       // addLocator_dup: refused ...
    CHECK(w->reader_locators.size() == 1 && !w->reader_locators[0].expectsInlineQos);  // ... nothing changes
    CHECK(w->reader_locator_add(loc(11), true));
    CHECK(w->reader_locators.size() == 2 && w->reader_locators[0].locator == loc(10));   // addLocator_keeps
    CHECK(w->reader_locators[0].locator != w->reader_locators[1].locator);               // addLocator_unique
    CHECK(s.empty());                                                   // registering sends nothing
    delete w;
    return done("12_StatelessWriter__reader_locator_add");
}

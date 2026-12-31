// Row: StatelessWriter.cpp StatelessWriter::unsent_changes_reset. resetUnsent_sends_all, resetUnsent_count,
// reset_add_empty: every cache change is re-queued for every locator, then sent.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(4, s);
    w->unsent_changes_reset();                                          // no locators: nothing to send
    CHECK(s.empty());
    w->reader_locator_add(loc(1), false);
    w->reader_locator_add(loc(2), false);
    w->writer_cache.changes = {chg(1), chg(2), chg(3)};
    w->reader_locators[0].unsent_changes = {chg(77)};                   // stale queue is replaced, not extended
    w->unsent_changes_reset();
    CHECK(s.size() == 2 * 3);                                           // resetUnsent_count: locators x cache size
    int to1 = 0, to2 = 0;
    for (const Sent& m : s) { if (m.port == 1) ++to1; if (m.port == 2) ++to2; }
    CHECK(to1 == 3 && to2 == 3);                                        // resetUnsent_sends_all
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());   // reset_add_empty
    s.clear();
    w->unsent_changes_reset();                                          // a second reset sends everything again
    CHECK(s.size() == 6);
    delete w;
    return done("16_StatelessWriter__unsent_changes_reset");
}

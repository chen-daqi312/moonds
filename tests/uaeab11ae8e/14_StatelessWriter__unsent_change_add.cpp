// Row: StatelessWriter.cpp StatelessWriter::unsent_change_add. addUnsent_sends, addUnsent_absent, reset_add_empty:
// a cached change is queued for every locator and sent; an uncached one queues nothing; queues end empty.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false);
    w->reader_locator_add(loc(2), false);
    CacheChange_t c2 = chg(2);
    c2.data = {0x22};
    w->writer_cache.changes = {chg(1), c2, chg(3)};
    w->unsent_change_add(sn(2));
    CHECK(s.size() == 2 && s[0].port == 1 && s[1].port == 2);           // addUnsent_sends: one per locator
    CHECK(s[0].buf.back() == 0x22 && s[1].buf.back() == 0x22);          // carrying that change's payload
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());   // reset_add_empty
    s.clear();
    w->unsent_change_add(sn(99));                                       // addUnsent_absent: nothing queued
    CHECK(s.empty());
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    w->reader_locators[0].unsent_changes = {chg(1)};                    // already queued work still goes out
    w->unsent_change_add(sn(99));
    CHECK(s.size() == 1 && s[0].port == 1);
    delete w;
    return done("14_StatelessWriter__unsent_change_add");
}

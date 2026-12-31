// Row: StatelessWriter.cpp StatelessWriter::unsent_changes_not_empty. drain_empties, drain_keeps, drain_count,
// drain_sends, drain_wellformed, drain_order, drain_idempotent, sendTrace_bracketed, sendTrace_one_lock.
#include <thread>
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false);
    w->reader_locator_add(loc(2), false);
    CacheChange_t c1 = chg(1), c3 = chg(3);
    c1.data = {0x11};
    c3.data = {0x33};
    w->writer_cache.changes = {c1, chg(2), c3};
    w->reader_locators[0].unsent_changes = {c3, c1};
    w->reader_locators[1].unsent_changes = {chg(2)};
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);                                               // drain_count
    CHECK(s[0].port == 1 && s[1].port == 1 && s[2].port == 2);          // drain_sends, per locator
    CHECK(s[0].buf.back() == 0x33 && s[1].buf.back() == 0x11);          // drain_order: queue order
    for (const Sent& m : s) {                                           // drain_wellformed: DATA, E|D, writer id
        CHECK(m.buf.size() >= 36 && m.buf[20] == 0x15 && m.buf[21] == 5);
        CHECK(m.buf[28] == 0 && m.buf[29] == 0 && m.buf[30] == 0 && m.buf[31] == 0);   // reader ENTITYID_UNKNOWN
        CHECK(m.buf[34] == 1 && m.buf[35] == 3);
    }
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());   // drain_empties
    CHECK(w->reader_locators.size() == 2 && w->reader_locators[0].locator == loc(1) && w->writer_cache.changes.size() == 3);  // drain_keeps
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);                                               // drain_idempotent
    delete w;

    // sendTrace_*: every send happens with the mutex held (seen from another thread), and it is free afterwards.
    StatelessWriter m(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 4);
    int sends = 0, heldDuringSend = 0;
    m.send_fn = [&](const Locator_t&, const CDRMessage_t&) {
        ++sends;
        bool got = true;
        std::thread t([&] { got = m.sendMutex.try_lock(); if (got) m.sendMutex.unlock(); });
        t.join();
        if (!got) ++heldDuringSend;
        return true;
    };
    m.reader_locator_add(loc(1), false);
    m.reader_locators[0].unsent_changes = {chg(1), chg(2)};
    m.unsent_changes_not_empty();
    CHECK(sends == 2 && heldDuringSend == 2);
    CHECK(m.sendMutex.try_lock());
    m.sendMutex.unlock();
    return done("15_StatelessWriter__unsent_changes_not_empty");
}

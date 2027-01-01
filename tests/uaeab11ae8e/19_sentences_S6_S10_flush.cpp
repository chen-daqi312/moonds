// Sentences S6-S10 of StatelessWriterReaderLocators.lean: flush_sent, flush_delivers, flush_empties,
// flush_locs, flush_idem_sent, reset_delivers_all, reset_empties, changeAdd_delivers, changeAdd_absent,
// changeAdd_empties, mkData_spec.
#include <algorithm>
#include "uaeab11ae8e/common.hpp"
using namespace ua;

/// The message a change is sent as (DATA with this writer's ids), serialised the way the writer does.
static std::vector<octet> expected(StatelessWriter& w, const CacheChange_t& c) {
    SubmsgData_t d = w.data_submessage(c);
    CDRMessage_t m;
    CDRMessageCreator::initCDRMsg(&m);
    CDRMessageCreator::createMessageData(&m, w.guid.guidPrefix, &d);
    return m.buffer;
}
static std::size_t delivered(StatelessWriter& w, const std::vector<Sent>& s, uint32_t port, const CacheChange_t& c) {
    std::vector<octet> e = expected(w, c);
    return std::count_if(s.begin(), s.end(), [&](const Sent& m) { return m.port == port && m.buf == e; });
}

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(8, s);
    CacheChange_t c1 = chg(1), c2 = chg(2), c3 = chg(3);
    c1.data = {0xa1}; c2.data = {0xa2}; c3.data = {0xa3};
    w->writer_cache.changes = {c1, c2, c3};
    w->reader_locator_add(loc(1), false);
    w->reader_locator_add(loc(2), false);
    w->reader_locators[0].unsent_changes = {c3, c1};
    w->reader_locators[1].unsent_changes = {c2};

    // flush_sent [S6]: the sent log grows by exactly the drained queues, locator by locator, in queue order.
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);
    CHECK(s[0].port == 1 && s[0].buf == expected(*w, c3));
    CHECK(s[1].port == 1 && s[1].buf == expected(*w, c1));
    CHECK(s[2].port == 2 && s[2].buf == expected(*w, c2));
    // flush_delivers [S6]: every queued change reached its own locator.
    CHECK(delivered(*w, s, 1, c3) == 1 && delivered(*w, s, 1, c1) == 1 && delivered(*w, s, 2, c2) == 1);
    CHECK(delivered(*w, s, 2, c1) == 0);
    // flush_empties [S7]: every queue is empty afterwards.
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    // flush_locs [S7]: the locators are unchanged.
    CHECK(w->reader_locators.size() == 2 && w->reader_locators[0].locator == loc(1) && w->reader_locators[1].locator == loc(2));
    // flush_idem_sent [S7]: a second flush sends nothing.
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);

    // reset_delivers_all [S8]: every locator receives every cached change, then the queues are empty.
    s.clear();
    w->unsent_changes_reset();
    CHECK(s.size() == 6);
    for (uint32_t p = 1; p <= 2; ++p)
        for (const CacheChange_t* c : {&c1, &c2, &c3}) CHECK(delivered(*w, s, p, *c) == 1);
    // reset_empties [S8]
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());

    // changeAdd_delivers [S9]: a cached change is queued on every locator and flushed to each.
    s.clear();
    w->unsent_change_add(sn(2));
    CHECK(s.size() == 2 && delivered(*w, s, 1, c2) == 1 && delivered(*w, s, 2, c2) == 1);
    // changeAdd_empties [S9]
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());

    // changeAdd_absent [S9]: an absent change queues nothing; the result is just a flush of what was there.
    s.clear();
    w->reader_locators[1].unsent_changes = {c1};
    w->unsent_change_add(sn(99));
    CHECK(s.size() == 1 && delivered(*w, s, 2, c1) == 1);
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());

    // mkData_spec [S10]: flags, ids and sequence number of the DATA submessage.
    SubmsgData_t d = w->data_submessage(c3);
    CHECK(d.dataFlag && d.endiannessFlag && !d.inlineQosFlag && !d.keyFlag);
    CHECK(d.readerId == EntityId_t() && d.writerId == w->guid.entityId && d.writerSN == sn(3));

    delete w;
    return done("19_sentences_S6_S10_flush");
}

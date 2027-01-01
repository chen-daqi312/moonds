// Sentences S2-S5 of StatelessWriterReaderLocators.lean: rlAdd_dup, rlAdd_fresh, rlAdd_nodup,
// eraseLoc_not_mem, rlRemove_present, rlRemove_absent.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

static std::size_t count(const StatelessWriter& w, const Locator_t& l) {
    std::size_t n = 0;
    for (const ReaderLocator& r : w.reader_locators) n += (r.locator == l);
    return n;
}

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(8, s);
    w->writer_cache.changes = {chg(1), chg(2)};

    // rlAdd_fresh [S3]: a new locator is appended, true, and its queue is the whole cache.
    CHECK(w->reader_locator_add(loc(1), false));
    CHECK(w->reader_locators.size() == 1 && w->reader_locators[0].locator == loc(1));
    CHECK(w->reader_locators[0].unsent_changes.size() == 2);
    CHECK(w->reader_locators[0].unsent_changes[0].sequenceNumber == sn(1));
    CHECK(w->reader_locators[0].unsent_changes[1].sequenceNumber == sn(2));

    // rlAdd_dup [S2]: a locator already present -> false, nothing changes.
    w->reader_locators[0].unsent_changes = {chg(2)};
    CHECK(!w->reader_locator_add(loc(1), true));
    CHECK(w->reader_locators.size() == 1 && w->reader_locators[0].unsent_changes.size() == 1);
    CHECK(!w->reader_locators[0].expectsInlineQos);

    // rlAdd_nodup [S4]: locators stay unique whatever is added.
    w->reader_locator_add(loc(2), false);
    w->reader_locator_add(loc(1), false);
    w->reader_locator_add(loc(2), true);
    w->reader_locator_add(loc(3), false);
    CHECK(w->reader_locators.size() == 3);
    for (uint32_t p = 1; p <= 3; ++p) CHECK(count(*w, loc(p)) == 1);

    // rlRemove_present [S5]: the matching locator is erased, true, the others stay in order.
    CHECK(w->reader_locator_remove(loc(2)));
    CHECK(w->reader_locators.size() == 2);
    CHECK(w->reader_locators[0].locator == loc(1) && w->reader_locators[1].locator == loc(3));
    // eraseLoc_not_mem: after erasing, the locator is no longer a member.
    CHECK(count(*w, loc(2)) == 0);

    // rlRemove_absent [S5]: no match -> false, nothing changes.
    CHECK(!w->reader_locator_remove(loc(9)));
    CHECK(!w->reader_locator_remove(loc(2)));
    CHECK(w->reader_locators.size() == 2);
    CHECK(w->reader_locators[0].locator == loc(1) && w->reader_locators[1].locator == loc(3));

    delete w;
    return done("18_sentences_S2_S5_locators");
}

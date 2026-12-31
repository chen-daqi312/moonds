#include "uf25acd142f_harness.hpp"

// ReaderLocator (type): a locator, the inline-QoS flag and the requested / unsent change lists.
UTEST(reader_locator_type) {
    ReaderLocator rl(loc(7400), true);
    CHECK(rl.locator == loc(7400));
    CHECK(rl.expectsInlineQos);
    CHECK(rl.requested_changes.empty() && rl.unsent_changes.empty());
}

// ReaderLocator::ReaderLocator: stores the locator and inline-QoS flag, both lists start empty.
UTEST(reader_locator_ctor) {
    ReaderLocator a(loc(1), false), b(loc(2), true);
    CHECK(a.locator == loc(1) && !a.expectsInlineQos);
    CHECK(b.locator == loc(2) && b.expectsInlineQos);
    CHECK(a.requested_changes.empty() && a.unsent_changes.empty());
}

// ReaderLocator::next_requested_change: false on empty, true otherwise; the caller receives the lowest
// sequence number (the result is visible to the caller) and it leaves the list.
UTEST(reader_locator_next_requested) {
    ReaderLocator rl(loc(1), false);
    CacheChange_t out = chg(77);
    CHECK(!rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 77);
    rl.requested_changes = {chg(5), chg(2), chg(9)};
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 2);
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 5);
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 9);
    CHECK(!rl.next_requested_change(out) && rl.requested_changes.empty());
    rl.requested_changes = {chg(3), chg(3)};
    CHECK(rl.next_requested_change(out) && rl.requested_changes.size() == 1);
}

// ReaderLocator::next_unsent_change: same selection on the unsent list; the requested list is untouched.
UTEST(reader_locator_next_unsent) {
    ReaderLocator rl(loc(1), false);
    CacheChange_t out;
    CHECK(!rl.next_unsent_change(out));
    rl.unsent_changes = {chg(4), chg(1)};
    rl.requested_changes = {chg(8)};
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 1);
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 4);
    CHECK(!rl.next_unsent_change(out) && rl.requested_changes.size() == 1);
}

// ReaderLocator::remove_requested_change: erases the first match and returns true; absent -> false, unchanged.
UTEST(reader_locator_remove_requested) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_requested_change(sn(1)));
    rl.requested_changes = {chg(2), chg(3), chg(2)};
    CHECK(!rl.remove_requested_change(sn(9)) && rl.requested_changes.size() == 3);
    CHECK(rl.remove_requested_change(sn(2)) && rl.requested_changes.size() == 2);
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 3 && toInt64(rl.requested_changes[1].sequenceNumber) == 2);
    rl.unsent_changes = {chg(3)};
    CHECK(rl.remove_requested_change(sn(3)) && rl.unsent_changes.size() == 1);
}

// ReaderLocator::remove_unsent_change: erases the first match and returns true; absent -> false, unchanged.
UTEST(reader_locator_remove_unsent) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_unsent_change(sn(1)));
    rl.unsent_changes = {chg(5), chg(6)};
    CHECK(!rl.remove_unsent_change(sn(9)) && rl.unsent_changes.size() == 2);
    CHECK(rl.remove_unsent_change(sn(5)) && rl.unsent_changes.size() == 1);
    CHECK(toInt64(rl.unsent_changes[0].sequenceNumber) == 6);
    rl.requested_changes = {chg(6)};
    CHECK(rl.remove_unsent_change(sn(6)) && rl.unsent_changes.empty() && rl.requested_changes.size() == 1);
}

// ReaderLocator::requested_changes_set: clears the old list, one entry per sequence number (even when the
// history lacks it), unsent list and locator untouched.
UTEST(reader_locator_requested_changes_set) {
    ReaderLocator rl(loc(3), true);
    HistoryCache hist(4);
    CacheChange_t c = chg(6); c.data = {1, 2, 3};
    hist.add_change(c);
    rl.requested_changes = {chg(100), chg(101)};
    rl.unsent_changes = {chg(1)};
    CHECK(rl.requested_changes_set({sn(6), sn(9)}, hist));
    CHECK(rl.requested_changes.size() == 2);
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 6 && rl.requested_changes[0].data.size() == 3);
    CHECK(toInt64(rl.requested_changes[1].sequenceNumber) == 9 && rl.requested_changes[1].data.empty());
    CHECK(rl.unsent_changes.size() == 1 && rl.locator == loc(3));
    CHECK(!rl.requested_changes_set({}, hist) && rl.requested_changes.empty());
    CHECK(rl.requested_changes_set({sn(6), sn(6)}, hist) && rl.requested_changes.size() == 2);
}

// ReaderLocator::~ReaderLocator: releases both change lists.
UTEST(reader_locator_dtor) {
    ReaderLocator* rl = new ReaderLocator(loc(1), false);
    rl->unsent_changes = {chg(1), chg(2)};
    rl->requested_changes = {chg(3)};
    delete rl;
    CHECK(true);
}

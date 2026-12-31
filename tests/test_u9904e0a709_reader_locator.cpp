// Unit u9904e0a709, module ReaderLocator.lean: one check group per theorem group.
#include "uf25acd142f_harness.hpp"

// § state — create_locator, create_expects, create_requested_empty, create_unsent_empty
UTEST(u99_rl_create) {
    ReaderLocator rl(loc(7), true);
    CHECK(rl.locator == loc(7) && rl.expectsInlineQos);
    CHECK(rl.requested_changes.empty() && rl.unsent_changes.empty());
}

// § min scan — scan_some_ne, scan_none, scan_singleton
UTEST(u99_rl_scan) {
    std::vector<CacheChange_t> empty;
    CHECK(ReaderLocator::select_next_change(empty) == nullptr);
    std::vector<CacheChange_t> one{chg(4)};
    CHECK(ReaderLocator::select_next_change(one) == nullptr);             // first already minimal
    std::vector<CacheChange_t> asc{chg(1), chg(5), chg(3)};
    CHECK(ReaderLocator::select_next_change(asc) == nullptr);
    std::vector<CacheChange_t> l{chg(6), chg(2), chg(9), chg(2), chg(1)};
    const CacheChange_t* p = ReaderLocator::select_next_change(l);
    CHECK(p == &l[4]);                                                     // strictly smaller only
    std::vector<CacheChange_t> tie{chg(6), chg(2), chg(2)};
    CHECK(ReaderLocator::select_next_change(tie) == &tie[1]);              // equal does not move it
}

// § next change — next_empty, next_nonempty, next_true_iff, next_empty_no_pointer, caller_pointer_unchanged
UTEST(u99_rl_next) {
    ReaderLocator rl(loc(1), false);
    const CacheChange_t* caller = nullptr;
    CHECK(!rl.next_requested_change(caller) && !rl.next_unsent_change(caller) && caller == nullptr);
    rl.requested_changes = {chg(5), chg(2)};
    rl.unsent_changes = {chg(8), chg(1)};
    CHECK(rl.next_requested_change(caller) && rl.next_unsent_change(caller));
    CHECK(caller == nullptr);                                     // passed by value
    CHECK(rl.requested_changes.size() == 2 && rl.unsent_changes.size() == 2);  // lists untouched
}

// § requested_changes_set — set_requested_content, set_requested_length, set_requested_forgets_old,
// set_requested_keeps_rest
UTEST(u99_rl_set_requested) {
    HistoryCache cache(4);
    cache.add_change(chg(2));
    ReaderLocator rl(loc(3), false);
    rl.requested_changes = {chg(50), chg(51), chg(52)};
    rl.unsent_changes = {chg(9)};
    rl.requested_changes_set({sn(2), sn(7)}, cache);
    CHECK(rl.requested_changes.size() == 2);
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 2 && toInt64(rl.requested_changes[1].sequenceNumber) == 7);
    CHECK(rl.unsent_changes.size() == 1 && rl.locator == loc(3));
}

// § removal — remove_empty, remove_head, remove_false_unchanged, remove_true_shrinks, remove_absent_false
UTEST(u99_rl_remove) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_requested_change(sn(1)) && !rl.remove_unsent_change(sn(1)));
    rl.unsent_changes = {chg(3), chg(4), chg(3)};
    CHECK(rl.remove_unsent_change(sn(3)) && rl.unsent_changes.size() == 2 && toInt64(rl.unsent_changes[0].sequenceNumber) == 4);
    CHECK(!rl.remove_unsent_change(sn(9)) && rl.unsent_changes.size() == 2);
    rl.requested_changes = {chg(6)};
    CHECK(rl.remove_requested_change(sn(6)) && rl.requested_changes.empty());
}

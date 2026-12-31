// Unit p3288f12ced: Endpoint, RTPSWriter, ReaderLocator and StatelessWriter behaviour.
#include <type_traits>

#include "check.hpp"
#include "moonds/rtps/StatelessWriter.hpp"

using namespace moonds::rtps;

static GUID_t makeGuid() {
    GUID_t g;
    for (int i = 0; i < 12; ++i) g.guidPrefix.value[i] = static_cast<octet>(i + 1);
    g.entityId = EntityId_t(0, 0, 1, 0x03);
    return g;
}
static Locator_t makeLoc(uint32_t port, octet last) {
    Locator_t l;
    l.port = port;
    l.address[15] = last;
    return l;
}
static SequenceNumber_t sn(int64_t v) { return fromInt64(v); }

int main() {
    // Endpoint::~Endpoint: endpoints are destroyed through the base, so the destructor is virtual.
    CHECK(std::has_virtual_destructor<Endpoint>::value);

    // Endpoint::Endpoint: every attribute is taken from its argument.
    {
        LocatorList_t uni{makeLoc(7411, 1)}, multi{makeLoc(7400, 239), makeLoc(7401, 240)};
        Endpoint* e = new Endpoint(makeGuid(), WITH_KEY, RELIABLE, STATEFUL, uni, multi);
        CHECK(e->guid == makeGuid());
        CHECK(e->topicKind == WITH_KEY);
        CHECK(e->reliabilityKind == RELIABLE);
        CHECK(e->stateKind == STATEFUL);
        CHECK(e->unicastLocatorList.size() == 1 && e->unicastLocatorList[0] == makeLoc(7411, 1));
        CHECK(e->multicastLocatorList.size() == 2 && e->multicastLocatorList[1] == makeLoc(7401, 240));
        delete e;
    }

    // RTPSWriter::~RTPSWriter: a writer is an endpoint and is destroyed through either base.
    CHECK((std::is_base_of<Endpoint, RTPSWriter>::value));
    CHECK(std::has_virtual_destructor<RTPSWriter>::value);

    // RTPSWriter::RTPSWriter: endpoint attributes pass through; no change issued yet; empty history of the given depth.
    {
        RTPSWriter w(makeGuid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t{makeLoc(1, 2)}, LocatorList_t{}, true, 5);
        CHECK(w.guid == makeGuid());
        CHECK(w.topicKind == NO_KEY && w.reliabilityKind == BEST_EFFORT && w.stateKind == STATELESS);
        CHECK(w.unicastLocatorList.size() == 1 && w.multicastLocatorList.empty());
        CHECK(w.pushMode);
        CHECK(toInt64(w.lastChangeSequenceNumber) == 0);
        CHECK(w.writer_cache.changes.empty() && w.writer_cache.get_capacity() == 5);
        CHECK(w.heartbeatPeriod.seconds == 3 && w.nackResponseDelay.fraction == 858993459u);
        RTPSWriter w2(makeGuid(), WITH_KEY, RELIABLE, STATEFUL, LocatorList_t{}, LocatorList_t{}, false, 1);
        CHECK(!w2.pushMode && w2.writer_cache.get_capacity() == 1);
    }

    // RTPSWriter::new_change: sequence numbers count 1, 2, 3...; the change carries kind, writer GUID, handle and data;
    // the history is not touched.
    {
        RTPSWriter w(makeGuid(), WITH_KEY, BEST_EFFORT, STATELESS, LocatorList_t{}, LocatorList_t{}, true, 4);
        InstanceHandle_t h{};
        h[0] = 0xAB;
        CacheChange_t c1 = w.new_change(ALIVE, {1, 2, 3}, h);
        CHECK(toInt64(c1.sequenceNumber) == 1);
        CHECK(c1.kind == ALIVE && c1.writerGUID == makeGuid() && c1.instanceHandle[0] == 0xAB);
        CHECK(c1.data == (std::vector<octet>{1, 2, 3}));
        CacheChange_t c2 = w.new_change(NOT_ALIVE_DISPOSED, {}, h);
        CHECK(toInt64(c2.sequenceNumber) == 2 && c2.kind == NOT_ALIVE_DISPOSED && c2.data.empty());
        CHECK(toInt64(w.lastChangeSequenceNumber) == 2);
        CHECK(w.writer_cache.changes.empty());
        w.lastChangeSequenceNumber = fromInt64(0xFFFFFFFFLL);
        CacheChange_t c3 = w.new_change(ALIVE, {}, h);  // carries into the high word
        CHECK(c3.sequenceNumber.high == 1 && c3.sequenceNumber.low == 0);
    }

    // ReaderLocator::~ReaderLocator: a reader locator is a value; it can be copied into and erased from containers.
    CHECK(std::is_destructible<ReaderLocator>::value);
    CHECK(std::is_copy_constructible<ReaderLocator>::value);

    // ReaderLocator::ReaderLocator: locator and inline-QoS expectation from the arguments; nothing requested or unsent.
    {
        ReaderLocator rl(makeLoc(7412, 9), true);
        CHECK(rl.locator == makeLoc(7412, 9));
        CHECK(rl.expectsInlineQos);
        CHECK(rl.requested_changes.empty() && rl.unsent_changes.empty());
        CHECK(!ReaderLocator(makeLoc(1, 1), false).expectsInlineQos);
    }

    // ReaderLocator::next_requested_change: lowest requested sequence number first, removed as it is taken; empty → false.
    {
        ReaderLocator rl(makeLoc(1, 1), false);
        CacheChange_t out;
        CHECK(!rl.next_requested_change(out));
        CacheChange_t a, b, c;
        a.sequenceNumber = sn(7); b.sequenceNumber = sn(3); c.sequenceNumber = sn(5);
        rl.requested_changes = {a, b, c};
        CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 3);
        CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 5);
        CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 7);
        CHECK(!rl.next_requested_change(out) && rl.requested_changes.empty());
    }

    // ReaderLocator::next_unsent_change: lowest unsent sequence number first, removed as it is taken; requested untouched.
    {
        ReaderLocator rl(makeLoc(1, 1), false);
        CacheChange_t out;
        CHECK(!rl.next_unsent_change(out));
        CacheChange_t a, b, r;
        a.sequenceNumber = sn(0x100000002LL); b.sequenceNumber = sn(2); r.sequenceNumber = sn(1);
        rl.unsent_changes = {a, b};
        rl.requested_changes = {r};
        CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 2);
        CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 0x100000002LL);
        CHECK(!rl.next_unsent_change(out));
        CHECK(rl.requested_changes.size() == 1);
    }

    // ReaderLocator::requested_changes_set: replaces the requested list with one entry per listed sequence
    // number (even one the history lacks); true when the list is non-empty.
    {
        HistoryCache hc(8);
        for (int i = 1; i <= 4; ++i) { CacheChange_t c; c.sequenceNumber = sn(i); c.data = {octet(i)}; hc.add_change(c); }
        ReaderLocator rl(makeLoc(1, 1), false);
        CHECK(rl.requested_changes_set({sn(2), sn(4), sn(9)}, hc));
        CHECK(rl.requested_changes.size() == 3);
        CHECK(rl.requested_changes_set({sn(2), sn(9)}, hc));
        CHECK(rl.requested_changes.size() == 2);
        CHECK(!rl.requested_changes_set({}, hc));
        CHECK(rl.requested_changes_set({sn(2), sn(3)}, hc));
        CacheChange_t out;
        CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 2 && out.data[0] == 2);
        CHECK(rl.requested_changes_set({sn(2)}, hc) && rl.requested_changes.size() == 1);
    }

    // StatelessWriter::~StatelessWriter: a stateless writer is a writer, destroyed through RTPSWriter or Endpoint.
    CHECK((std::is_base_of<RTPSWriter, StatelessWriter>::value));
    CHECK(std::has_virtual_destructor<StatelessWriter>::value);

    // StatelessWriter::StatelessWriter: a writer whose state kind is STATELESS, with no reader locators yet.
    {
        Endpoint* e = new StatelessWriter(makeGuid(), NO_KEY, BEST_EFFORT, LocatorList_t{makeLoc(5, 5)}, LocatorList_t{}, true, 3);
        StatelessWriter* sw = static_cast<StatelessWriter*>(e);
        CHECK(sw->stateKind == STATELESS);
        CHECK(sw->guid == makeGuid() && sw->topicKind == NO_KEY && sw->reliabilityKind == BEST_EFFORT);
        CHECK(sw->pushMode && sw->writer_cache.get_capacity() == 3);
        CHECK(sw->reader_locators.empty());
        CHECK(toInt64(sw->lastChangeSequenceNumber) == 0);
        delete e;
    }

    // StatelessWriter::reader_locator_add: a new locator is appended with its inline-QoS flag; a duplicate is refused.
    {
        StatelessWriter sw(makeGuid(), NO_KEY, BEST_EFFORT, LocatorList_t{}, LocatorList_t{}, true, 3);
        CHECK(sw.reader_locator_add(makeLoc(7410, 1), true));
        CHECK(sw.reader_locator_add(makeLoc(7411, 1), false));
        CHECK(!sw.reader_locator_add(makeLoc(7410, 1), false));
        CHECK(sw.reader_locators.size() == 2);
        CHECK(sw.reader_locators[0].locator == makeLoc(7410, 1) && sw.reader_locators[0].expectsInlineQos);
        CHECK(!sw.reader_locators[1].expectsInlineQos);
        CHECK(sw.reader_locators[1].unsent_changes.empty());
    }

    // StatelessWriter::reader_locator_remove: the matching locator goes, the others keep their order; absent → false.
    {
        StatelessWriter sw(makeGuid(), NO_KEY, BEST_EFFORT, LocatorList_t{}, LocatorList_t{}, true, 3);
        sw.reader_locator_add(makeLoc(1, 1), false);
        sw.reader_locator_add(makeLoc(2, 1), false);
        sw.reader_locator_add(makeLoc(3, 1), false);
        CHECK(sw.reader_locator_remove(makeLoc(2, 1)));
        CHECK(sw.reader_locators.size() == 2);
        CHECK(sw.reader_locators[0].locator == makeLoc(1, 1) && sw.reader_locators[1].locator == makeLoc(3, 1));
        CHECK(!sw.reader_locator_remove(makeLoc(2, 1)));
        CHECK(!sw.reader_locator_remove(makeLoc(1, 2)));
        CHECK(sw.reader_locator_add(makeLoc(2, 1), false));  // can be added again
    }

    // StatelessWriter::unsent_changes_reset: every locator's unsent list becomes the whole history, in order.
    {
        StatelessWriter sw(makeGuid(), NO_KEY, BEST_EFFORT, LocatorList_t{}, LocatorList_t{}, true, 4);
        sw.unsent_changes_reset();  // no locators: nothing happens
        sw.reader_locator_add(makeLoc(1, 1), false);
        sw.reader_locator_add(makeLoc(2, 1), true);
        InstanceHandle_t h{};
        for (int i = 0; i < 3; ++i) sw.writer_cache.add_change(sw.new_change(ALIVE, {octet(i)}, h));
        sw.unsent_changes_reset();
        for (const ReaderLocator& rl : sw.reader_locators) {
            CHECK(rl.unsent_changes.size() == 3);
            CHECK(toInt64(rl.unsent_changes[0].sequenceNumber) == 1 && toInt64(rl.unsent_changes[2].sequenceNumber) == 3);
        }
        CacheChange_t out;
        CHECK(sw.reader_locators[0].next_unsent_change(out) && toInt64(out.sequenceNumber) == 1);
        CHECK(sw.reader_locators[0].unsent_changes.size() == 2);
        sw.unsent_changes_reset();  // sent changes become unsent again
        CHECK(sw.reader_locators[0].unsent_changes.size() == 3);
        CHECK(sw.writer_cache.remove_change(sn(2)));
        sw.unsent_changes_reset();
        CHECK(sw.reader_locators[1].unsent_changes.size() == 2);
        CHECK(sw.reader_locators[0].requested_changes.empty());
    }

    DONE();
}

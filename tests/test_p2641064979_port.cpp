// Unit p2641064979: Endpoint, RTPSReader, RTPSWriter, StatelessReader and ThreadSend definitions.
#include <type_traits>

#include "check.hpp"
#include "moonds/rtps/StatelessReader.hpp"
#include "moonds/rtps/RTPSWriter.hpp"
#include "moonds/rtps/ThreadSend.hpp"

using namespace moonds::rtps;

static Locator_t loopback(uint32_t port) {
    Locator_t l; l.port = port; l.address[12] = 127; l.address[15] = 1; return l;
}

int main() {
    static_assert(std::is_base_of<RTPSReader, StatelessReader>::value, "stateless reader is a reader");
    static_assert(std::has_virtual_destructor<Endpoint>::value, "endpoint destructor is virtual");
    GUID_t g; g.guidPrefix.value[0] = 7; g.entityId.value[3] = 0x04;
    LocatorList_t uni{loopback(7400)}, multi;

    {  // StatelessReader: explicit constructor
        StatelessReader r(g, WITH_KEY, BEST_EFFORT, uni, multi, true, 4);
        CHECK(r.guid == g && r.topicKind == WITH_KEY && r.stateKind == STATELESS);
        CHECK(r.expectsInlineQos && r.reader_cache.get_capacity() == 4);
        CHECK(r.unicastLocatorList == uni && r.multicastLocatorList.empty());
    }
    {  // params constructor forces STATELESS; init copies params
        ReaderParams p; p.stateKind = STATEFUL; p.expectsInlineQos = true; p.historySize = 9;
        p.unicastLocatorList = uni;
        StatelessReader r(g, p);
        CHECK(r.stateKind == STATELESS && r.expectsInlineQos && r.reader_cache.get_capacity() == 9);
        ReaderParams q; q.historySize = 2; q.multicastLocatorList = uni;
        r.init(q);
        CHECK(!r.expectsInlineQos && r.reader_cache.get_capacity() == 2);
        CHECK(r.unicastLocatorList.empty() && r.multicastLocatorList == uni && r.stateKind == STATELESS);
    }
    {  // change_received stores, refuses duplicates and overflow; virtual delete chain
        RTPSReader* p = new StatelessReader(g, NO_KEY, BEST_EFFORT, uni, multi, false, 2);
        StatelessReader& r = *static_cast<StatelessReader*>(p);
        CacheChange_t c; c.sequenceNumber = SequenceNumber_t{0, 1};
        CHECK(r.change_received(c));
        CHECK(!r.change_received(c));
        c.sequenceNumber = SequenceNumber_t{0, 2};
        CHECK(r.change_received(c));
        c.sequenceNumber = SequenceNumber_t{0, 3};
        CHECK(!r.change_received(c));
        delete p;
    }
    {  // Endpoint / RTPSWriter / ThreadSend are still constructible
        Endpoint e(g, NO_KEY, RELIABLE, STATEFUL, uni, multi);
        CHECK(e.guid == g);
        RTPSWriter w(g, NO_KEY, BEST_EFFORT, STATELESS, uni, multi, true, 3);
        InstanceHandle_t h{};
        CHECK(toInt64(w.new_change(ALIVE, {1}, h).sequenceNumber) == 1);
        ThreadSend ts;
    }
    DONE();
}

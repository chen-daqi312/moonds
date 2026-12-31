// Unit p8e4eba59ce: Endpoint, RTPSReader, RTPSWriter, ThreadListen and ThreadSend definitions.
#include <chrono>
#include <cstring>
#include <thread>
#include <type_traits>

#include "check.hpp"
#include "moonds/rtps/RTPSReader.hpp"
#include "moonds/rtps/RTPSWriter.hpp"
#include "moonds/rtps/ThreadListen.hpp"
#include "moonds/rtps/ThreadSend.hpp"

using namespace moonds::rtps;

static Locator_t loopback(uint32_t port) {
    Locator_t l; l.port = port; l.address[12] = 127; l.address[15] = 1; return l;
}

int main() {
    static_assert(std::is_base_of<Endpoint, RTPSReader>::value, "reader is an endpoint");
    static_assert(std::is_base_of<Endpoint, RTPSWriter>::value, "writer is an endpoint");
    GUID_t g; g.guidPrefix.value[0] = 7; g.entityId.value[3] = 0x04;
    LocatorList_t uni{loopback(7400)}, multi;

    // Endpoint / RTPSReader constructors and destructors.
    {
        Endpoint e(g, WITH_KEY, RELIABLE, STATEFUL, uni, multi);
        CHECK(e.guid == g && e.topicKind == WITH_KEY && e.reliabilityKind == RELIABLE && e.stateKind == STATEFUL);
        CHECK(e.unicastLocatorList.size() == 1 && e.multicastLocatorList.empty());
        RTPSReader r(g, NO_KEY, BEST_EFFORT, STATELESS, uni, multi, true, 12);
        CHECK(r.guid == g && r.expectsInlineQos && r.reader_cache.get_capacity() == 12);
        CHECK(r.unicastLocatorList == uni);
        Endpoint* p = new RTPSReader(g, NO_KEY, BEST_EFFORT, STATELESS, uni, multi, false, 3);
        delete p;  // virtual destructor chain
    }
    // RTPSWriter: constructor, new_change, destructor.
    {
        GUID_t wg = g; wg.entityId.value[3] = 0x03;
        RTPSWriter w(wg, NO_KEY, BEST_EFFORT, STATELESS, uni, multi, true, 5);
        CHECK(w.pushMode && w.writer_cache.get_capacity() == 5);
        InstanceHandle_t h{};
        CacheChange_t c1 = w.new_change(ALIVE, {1, 2}, h);
        CacheChange_t c2 = w.new_change(NOT_ALIVE_DISPOSED, {}, h);
        CHECK(toInt64(c1.sequenceNumber) == 1 && toInt64(c2.sequenceNumber) == 2);
        CHECK(c1.writerGUID == wg && c1.data.size() == 2 && c2.kind == NOT_ALIVE_DISPOSED);
    }
    // ThreadSend -> ThreadListen over loopback.
    {
        GuidPrefix_t prefix; prefix.value[0] = 9;
        std::atomic<int> handled{0};
        ThreadListen tl(prefix, [&](const MessageReceiver&) { ++handled; });
        CHECK(!tl.isListening());
        CHECK(tl.init_thread(loopback(0)));
        CHECK(tl.isListening() && tl.locator().port != 0);
        CHECK(!tl.init_thread(loopback(0)));  // second call refused
        Locator_t bad = loopback(1); bad.kind = 2;
        ThreadListen tl2(prefix);
        CHECK(!tl2.init_thread(bad));

        ThreadSend ts;
        CHECK(ts.isOpen());
        CDRMessage_t m;
        m.buffer = {'R', 'T', 'P', 'S', 2, 1, 1, 1};
        m.buffer.resize(20, 0);
        m.w_pos = 20;
        CHECK(ts.sendSync(&m, nullptr, tl.locator()));
        CDRMessage_t junk; junk.buffer = {1, 2, 3}; junk.w_pos = 3;
        CHECK(ts.sendSync(&junk, nullptr, tl.locator()));
        for (int i = 0; i < 100 && tl.receivedCount() < 2; ++i) std::this_thread::sleep_for(std::chrono::milliseconds(20));
        CHECK(tl.receivedCount() == 2 && tl.acceptedCount() == 1 && handled == 1);
        // Rejected sends.
        CDRMessage_t empty;
        CHECK(!ts.sendSync(nullptr, nullptr, tl.locator()));
        CHECK(!ts.sendSync(&empty, nullptr, tl.locator()));
        CHECK(!ts.sendSync(&m, nullptr, bad));
    }
    DONE();
}

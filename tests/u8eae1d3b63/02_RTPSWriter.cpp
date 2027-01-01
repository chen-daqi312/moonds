// Row: HistoryCache.h RTPSWriter -> RTPSWriter.hpp RTPSWriter (type): the writer a history cache belongs to
// (OwnedHistory.owner; `rtpswriter` back-reference) and which add_change notifies.
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::is_base_of<Endpoint, RTPSWriter>::value, "a writer is an endpoint");

int main() {
    // stateless_notified: adding to a stateless writer's history calls unsent_change_add afterwards.
    std::vector<Sent> out;
    std::unique_ptr<StatelessWriter> w(makeWriter(8, out));
    w->reader_locator_add(loc(7400), false);
    CHECK(w->stateKind == STATELESS);
    CHECK(out.empty());
    CHECK(w->writer_cache.add_change(chg(1)));
    // the notification sends the change to the reader locator and empties its unsent list
    CHECK(out.size() == 1 && out[0].port == 7400 && w->reader_locators[0].unsent_changes.empty());
    // owner_stable: changing the stored changes never changes the owning writer.
    CHECK(w->writer_cache.rtpswriter == static_cast<RTPSWriter*>(w.get()));
    w->writer_cache.add_change(chg(2));
    w->writer_cache.remove_change(sn(1));
    CHECK(w->writer_cache.rtpswriter == static_cast<RTPSWriter*>(w.get()));
    // stateful_not_notified: a stateful writer (empty else branch) records nothing in a reader locator.
    RTPSWriter sw(guid(2, 0x03), NO_KEY, RELIABLE, STATEFUL, LocatorList_t(), LocatorList_t(), true, 4);
    CHECK(sw.stateKind == STATEFUL);
    CHECK(sw.writer_cache.add_change(chg(1)) && sw.writer_cache.changes.size() == 1);
    return done("02_RTPSWriter");
}

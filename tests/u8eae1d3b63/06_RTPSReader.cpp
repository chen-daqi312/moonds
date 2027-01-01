// Row: Participant.h RTPSReader -> RTPSReader.hpp RTPSReader (type): a reader endpoint attached as 'R'.
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::is_base_of<Endpoint, RTPSReader>::value, "a reader is an endpoint");

int main() {
    RTPSReader r(guid(1, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, true, 3);
    CHECK(r.expectsInlineQos && r.reader_cache.get_capacity() == 3 && Participant::isReaderKind(r) && !Participant::isWriterKind(r));
    Participant p(me());
    // attach_mem / attach_keeps: attached to the reader set, every endpoint already attached is kept.
    RTPSWriter w(guid(2, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, true, 3);
    CHECK(p.assignEnpointToListenThreads(&w, 'W') == 0 && p.assignEnpointToListenThreads(&r, 'R') == 0);
    CHECK(p.listenThreads().size() == 1);
    const ListenThread& t = *p.listenThreads()[0];
    CHECK(t.assocReaders.size() == 1 && t.assocReaders[0] == &r && t.assocWriters.size() == 1 && t.assocWriters[0] == &w);
    // A writer-kind endpoint is not accepted as a reader.
    CHECK(p.addReader(&w) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE && p.readers().empty());
    CHECK(p.addReader(&r) == 0 && p.readers().size() == 1 && r.participant == &p);
    return done("06_RTPSReader");
}

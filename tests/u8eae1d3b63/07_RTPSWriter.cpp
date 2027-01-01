// Row: Participant.h RTPSWriter -> RTPSWriter.hpp RTPSWriter (type): a writer endpoint attached as 'W'.
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    WriterParams wp; wp.pushMode = false; wp.historySize = 7; wp.unicastLocatorList = {loc(1)};
    RTPSWriter w(guid(1, 0x03), wp);
    CHECK(!w.pushMode && w.writer_cache.get_capacity() == 7 && Participant::isWriterKind(w) && !Participant::isReaderKind(w));
    Participant p(me());
    CHECK(p.addWriter(&w) == 0 && p.writers().size() == 1 && w.participant == &p);
    // A reader-kind endpoint is not accepted as a writer.
    RTPSReader r(guid(2, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, false, 2);
    CHECK(p.addWriter(&r) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE && p.writers().size() == 1);
    // attach_mem for the writer set: an assigned writer is listed in assocWriters only.
    CHECK(p.assignEnpointToListenThreads(&w, 'W') == 0);
    CHECK(p.listenThreads().size() == 1 && p.listenThreads()[0]->assocWriters[0] == &w && p.listenThreads()[0]->assocReaders.empty());
    return done("07_RTPSWriter");
}

// Row: RTPSWriter.h RTPSWriter -> RTPSWriter.hpp RTPSWriter. A writer is an Endpoint in push mode,
// and a listen thread records it among its writers, apart from its readers.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    auto w = makeWriter(5);
    Endpoint* base = w.get();
    CHECK(base->guid == guid(1, 5, 0x02));
    CHECK(Participant::isWriterKind(*w) && !Participant::isReaderKind(*w));
    GuidPrefix_t prefix; prefix.value[0] = 1;
    ThreadListen t(prefix);
    CHECK(!t.hasEndpoints());
    CHECK(t.addWriter(w.get()));
    CHECK(t.hasEndpoints());
    const auto writers = t.assocWriters();
    CHECK(writers.size() == 1 && writers[0] == w.get());
    CHECK(t.assocReaders().empty());
    CHECK(!t.addWriter(nullptr));
    return done("05_RTPSWriter");
}

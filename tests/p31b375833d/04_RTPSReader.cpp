// Row: RTPSReader.h RTPSReader -> RTPSReader.hpp RTPSReader. A reader is an Endpoint with its own
// inline-QoS flag and history, and a listen thread records it among its readers.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    auto r = makeReader(4);
    Endpoint* base = r.get();
    CHECK(base->guid == guid(1, 4, 0x04));
    CHECK(Participant::isReaderKind(*r) && !Participant::isWriterKind(*r));
    CHECK(!r->expectsInlineQos);
    GuidPrefix_t prefix; prefix.value[0] = 1;
    ThreadListen t(prefix);
    CHECK(t.addReader(r.get()));
    CHECK(t.addReader(r.get()));  // a second add is idempotent
    const auto readers = t.assocReaders();
    CHECK(readers.size() == 1 && readers[0] == r.get());
    CHECK(t.assocWriters().empty());
    CHECK(!t.addReader(nullptr));
    return done("04_RTPSReader");
}

// Row: ThreadListen.h RTPSReader -> RTPSReader.hpp RTPSReader. Removing a reader by GUID takes it
// off the thread and clears its back-pointer; an unknown GUID changes nothing.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    GuidPrefix_t prefix; prefix.value[0] = 1;
    ThreadListen t(prefix);
    auto a = makeReader(1), b = makeReader(2);
    CHECK(t.addReader(a.get()) && t.addReader(b.get()));
    CHECK(!t.removeEndpoint(guid(1, 9, 0x04)));
    CHECK(t.assocReaders().size() == 2);
    CHECK(t.removeEndpoint(a->guid));
    CHECK(a->threadListen == nullptr);
    CHECK(b->threadListen == &t);
    const auto readers = t.assocReaders();
    CHECK(readers.size() == 1 && readers[0] == b.get());
    return done("06_ThreadListen_RTPSReader");
}

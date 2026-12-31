// Row: ThreadListen.h RTPSWriter -> RTPSWriter.hpp RTPSWriter. When the thread is destroyed, the
// writers (and readers) it fed no longer point at it.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    auto w = makeWriter(7);
    auto r = makeReader(8);
    {
        GuidPrefix_t prefix; prefix.value[0] = 1;
        ThreadListen t(prefix);
        CHECK(t.addWriter(w.get()) && t.addReader(r.get()));
        CHECK(w->threadListen == &t && r->threadListen == &t);
        CHECK(t.removeEndpoint(w->guid));
        CHECK(!t.removeEndpoint(w->guid));  // already gone
        CHECK(t.addWriter(w.get()));
    }
    CHECK(w->threadListen == nullptr);
    CHECK(r->threadListen == nullptr);
    return done("07_ThreadListen_RTPSWriter");
}

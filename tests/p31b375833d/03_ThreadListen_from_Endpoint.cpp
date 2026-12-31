// Row: Endpoint.h ThreadListen -> ThreadListen.hpp ThreadListen. An endpoint learns which listen
// thread delivers its traffic, and can be owned by one thread at a time.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    GuidPrefix_t prefix; prefix.value[0] = 1;
    ThreadListen t1(prefix), t2(prefix);
    auto r = makeReader(1);
    Endpoint* asEndpoint = r.get();
    CHECK(!asEndpoint->isListened());
    CHECK(t1.addReader(r.get()));
    CHECK(asEndpoint->threadListen == &t1 && asEndpoint->isListened());
    // Already listened by t1: t2 refuses it and the back-pointer stays on t1.
    CHECK(!t2.addReader(r.get()));
    CHECK(asEndpoint->threadListen == &t1);
    CHECK(!t2.hasEndpoints());
    // Detached from t1, it can move to t2.
    CHECK(t1.removeEndpoint(r->guid));
    CHECK(t2.addReader(r.get()));
    CHECK(asEndpoint->threadListen == &t2);
    return done("03_ThreadListen_from_Endpoint");
}

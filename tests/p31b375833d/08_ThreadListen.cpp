// Row: ThreadListen.h ThreadListen -> ThreadListen.hpp ThreadListen. The thread binds a loopback
// port, listens while endpoints are attached, refuses a second init and stops on destruction.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    GuidPrefix_t prefix; prefix.value[0] = 1;
    auto r = makeReader(1);
    ThreadListen t(prefix);
    CHECK(!t.isListening());
    CHECK(t.init_thread(loopback(0)));
    CHECK(t.locator().port != 0);
    CHECK(eventually([&] { return t.isListening(); }));
    CHECK(!t.init_thread(loopback(0)));
    CHECK(t.addReader(r.get()));
    CHECK(t.hasEndpoints() && r->isListened());
    Locator_t bad = loopback(70000);  // above 65535
    ThreadListen u(prefix);
    CHECK(!u.init_thread(bad));
    return done("08_ThreadListen");
}

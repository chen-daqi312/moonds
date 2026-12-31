// Row: ThreadSend.h ThreadSend -> ThreadSend.hpp ThreadSend. A datagram sent through ThreadSend
// on behalf of a writer reaches a ThreadListen bound on loopback; bad input is refused.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    GuidPrefix_t prefix; prefix.value[0] = 1;
    ThreadListen listener(prefix);
    CHECK(listener.init_thread(loopback(0)));
    const Locator_t dest = listener.locator();

    ThreadSend sender;
    CHECK(sender.isOpen());
    auto w = makeWriter(9);
    CDRMessage_t msg;
    msg.buffer = {'R', 'T', 'P', 'S', 2, 1, 1, 15};
    CHECK(sender.sendSync(&msg, w.get(), dest));
    CHECK(eventually([&] { return listener.receivedCount() >= 1; }));

    CDRMessage_t empty;
    CHECK(!sender.sendSync(&empty, w.get(), dest));
    CHECK(!sender.sendSync(nullptr, w.get(), dest));
    CHECK(!sender.sendSync(&msg, nullptr, loopback(70000)));
    return done("09_ThreadSend");
}

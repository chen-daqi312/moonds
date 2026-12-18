#include "moonds/rtps/MessageReceiver.hpp"

#include <cstdio>
#include <memory>

using moonds::rtps::MessageReceiver;

static int failures = 0;
#define CHECK(c) do { if (!(c)) { std::fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

int main() {
    {
        MessageReceiver r;
        CHECK(r.sourceVersion().major == 2 && r.sourceVersion().minor == 1);
        CHECK(r.sourceVendorId() == MessageReceiver::kVendorIdUnknown);
        for (auto b : r.sourceGuidPrefix()) CHECK(b == 0);
        for (auto b : r.destGuidPrefix()) CHECK(b == 0);
        CHECK(r.unicastReplyLocatorList().size() == 1);
        CHECK(r.unicastReplyLocatorList()[0].kind == MessageReceiver::kLocatorKindInvalid);
        CHECK(r.multicastReplyLocatorList().size() == 1);
        CHECK(r.multicastReplyLocatorList()[0].kind == MessageReceiver::kLocatorKindInvalid);
        CHECK(!r.haveTimestamp());
        CHECK(r.timestamp().seconds == 0 && r.timestamp().fraction == 0);
        CHECK(r.bufferCapacity() >= MessageReceiver::kDefaultBufferSize);
    }
    {
        auto r = std::make_unique<MessageReceiver>(1024);
        CHECK(r->bufferCapacity() >= 1024);
        r.reset();  // destructor runs; ASan/valgrind would flag leaks or double frees
        CHECK(!r);
    }
    if (failures) return 1;
    std::puts("message_receiver_test: all checks passed");
    return 0;
}

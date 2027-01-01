// Unit ubf7365a761, MessageReceiverInterpreterState.lean: each submessage header gives kind and body length; the
// receiver dispatches on the kind, skips an unknown kind by its length, and stops at the end or at a last submessage.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
static bool isUnknown(const GuidPrefix_t& p) { return p == GUIDPREFIX_UNKNOWN; }
int main() {
    MessageReceiver r;
    Bytes m = cat(cat(cat(header(), submsg(0x7f, 0, Bytes{1, 2, 3, 4})), user(SUBMSG_DATA)), pad());
    CHECK(feed(r, m));
    const auto& d = r.dispatched();
    CHECK(d.size() == 3u);
    if (d.size() == 3u) {
        CHECK(d[0].header.id == 0x7f && d[0].header.length == 4u && !d[0].action.handled);
        CHECK(d[1].body == d[0].body + 4 + 4);  // skipped by its length, then the next header
        CHECK(d[1].action.handled && d[1].action.handler == SubmessageHandler::Data);
        CHECK(d[2].action.handled && d[2].action.handler == SubmessageHandler::Pad);
        CHECK(d[2].last && !d[0].last && !d[1].last);  // the final one reaches the end
    }
    CHECK(r.deliveries().size() == 1u && r.deliveries()[0].kind == SubmessageHandler::Data);
    // A submessage whose length runs past the message end stops the walk.
    Bytes over = cat(cat(header(), user(SUBMSG_DATA)), Bytes{SUBMSG_DATA, 1, 200, 0});
    feed(r, over);
    CHECK(r.dispatched().size() <= 1u || r.dispatched().back().last);
    return done("M4 walk");
}

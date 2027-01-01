// Unit ubf7365a761, MessageReceiverInterpreterState.lean: reset returns the interpreter state to its initial values:
// unknown source prefix, the receiving participant as destination, empty reply locator lists, no timestamp.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
static bool isUnknown(const GuidPrefix_t& p) { return p == GUIDPREFIX_UNKNOWN; }
int main() {
    ReceiverState s = MessageReceiver::initialState(me());
    CHECK(isUnknown(s.sourceGuidPrefix));
    CHECK(s.destGuidPrefix == me());
    CHECK(s.unicastReplyLocatorList.empty() && s.multicastReplyLocatorList.empty());
    CHECK(!s.haveTimestamp);
    // Each message starts from that state again: nothing the INFO_* of one message set survives into the next.
    MessageReceiver r;
    CHECK(feed(r, cat(cat(cat(cat(header(), infoDst(80)), infoTs(5)), infoReply({7500})), user(SUBMSG_DATA))));
    CHECK(r.deliveries().size() == 1u && r.deliveries()[0].state.haveTimestamp);
    CHECK(feed(r, cat(header(), user(SUBMSG_DATA))));
    CHECK(r.deliveries().size() == 1u);
    const ReceiverState& d = r.deliveries()[0].state;
    CHECK(!d.haveTimestamp);
    CHECK(d.destGuidPrefix == me());
    CHECK(d.multicastReplyLocatorList.empty());
    CHECK(MessageReceiver::initialState(me()).destGuidPrefix == me());  // depends on me alone
    return done("M1 reset");
}

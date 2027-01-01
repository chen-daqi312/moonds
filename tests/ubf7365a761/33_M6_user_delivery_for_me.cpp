// Unit ubf7365a761, MessageReceiverInterpreterState.lean: DATA, HEARTBEAT, GAP and ACKNACK are delivered with the
// current interpreter state; they are for this participant only when the destination prefix is its prefix.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
static bool isUnknown(const GuidPrefix_t& p) { return p == GUIDPREFIX_UNKNOWN; }
int main() {
    MessageReceiver r;
    Bytes m = header();
    m = cat(m, user(SUBMSG_DATA)); m = cat(m, user(SUBMSG_HEARTBEAT));
    m = cat(m, infoDst(80));
    m = cat(m, user(SUBMSG_GAP)); m = cat(m, user(SUBMSG_ACKNACK));
    CHECK(feed(r, m));
    const auto& d = r.deliveries();
    CHECK(d.size() == 4u);
    if (d.size() != 4u) return done("M6 delivery");
    CHECK(d[0].kind == SubmessageHandler::Data && d[1].kind == SubmessageHandler::Heartbeat);
    CHECK(d[2].kind == SubmessageHandler::Gap && d[3].kind == SubmessageHandler::AckNack);
    CHECK(deliveredForMe(me(), d[0]) && deliveredForMe(me(), d[1]));
    CHECK(!deliveredForMe(me(), d[2]) && !deliveredForMe(me(), d[3]));
    for (const auto& x : d) CHECK(isUserSubmessage(x.kind));
    CHECK(r.dispatched()[d[2].index].action.handler == SubmessageHandler::Gap);
    return done("M6 delivery");
}

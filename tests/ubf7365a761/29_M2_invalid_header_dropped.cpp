// Unit ubf7365a761, MessageReceiverInterpreterState.lean: processMsg resets, then reads the header; a message without
// the "RTPS" magic or shorter than a header is dropped without touching any endpoint.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
static bool isUnknown(const GuidPrefix_t& p) { return p == GUIDPREFIX_UNKNOWN; }
int main() {
    MessageReceiver r;
    Bytes shortMsg = {'R', 'T', 'P', 'S', 2, 1, 1, 2, 0, 0};
    CHECK(!feed(r, shortMsg));
    CHECK(r.lastError() == ReceiverError::TooShort);
    CHECK(r.deliveries().empty());
    Bytes bad = cat(header(), user(SUBMSG_DATA));
    bad[0] = 'X';
    CHECK(!feed(r, bad));
    CHECK(r.lastError() == ReceiverError::IncorrectHeader);
    CHECK(r.deliveries().empty());
    // A good message after a dropped one is interpreted normally.
    CHECK(feed(r, cat(header(), user(SUBMSG_DATA))));
    CHECK(r.deliveries().size() == 1u);
    return done("M2 invalid header");
}

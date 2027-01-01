// Unit ubf7365a761, MessageReceiverInterpreterState.lean: INFO_SRC replaces source version/vendor/prefix; INFO_DST
// replaces the destination prefix (unknown = the receiving participant); INFO_TS sets or, with invalidate, clears the
// timestamp; INFO_REPLY replaces the reply locator lists; PAD changes nothing.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
static bool isUnknown(const GuidPrefix_t& p) { return p == GUIDPREFIX_UNKNOWN; }
int main() {
    MessageReceiver r;
    std::vector<uint32_t> multi = {7600};
    Bytes m = header();
    m = cat(m, infoSrc(60, 2, 2, 3, 4)); m = cat(m, user(SUBMSG_DATA));        // 0
    m = cat(m, infoDst(80));             m = cat(m, user(SUBMSG_DATA));        // 1
    m = cat(m, infoDst(0));              m = cat(m, user(SUBMSG_DATA));        // 2
    m = cat(m, infoTs(5));               m = cat(m, user(SUBMSG_DATA));        // 3
    m = cat(m, infoReply({7500}, &multi)); m = cat(m, user(SUBMSG_DATA));      // 4
    m = cat(m, pad());                   m = cat(m, user(SUBMSG_DATA));        // 5
    m = cat(m, infoTsInvalid());         m = cat(m, user(SUBMSG_DATA));        // 6
    CHECK(feed(r, m));
    const auto& d = r.deliveries();
    CHECK(d.size() == 7u);
    if (d.size() != 7u) return done("M5 info");
    CHECK(d[0].state.sourceGuidPrefix.value[0] == 60 && d[0].state.sourceVersion.minor == 2);
    CHECK(d[0].state.sourceVendorId.v[0] == 3 && d[0].state.sourceVendorId.v[1] == 4);
    CHECK(d[1].state.destGuidPrefix.value[0] == 80);
    CHECK(d[2].state.destGuidPrefix == me());
    CHECK(!d[2].state.haveTimestamp && d[3].state.haveTimestamp && d[3].state.timestamp.seconds == 5);
    CHECK(d[4].state.unicastReplyLocatorList.size() == 1u && d[4].state.unicastReplyLocatorList[0].port == 7500u);
    CHECK(d[4].state.multicastReplyLocatorList.size() == 1u && d[4].state.multicastReplyLocatorList[0].port == 7600u);
    CHECK(d[5].state.haveTimestamp && d[5].state.unicastReplyLocatorList.size() == 1u);  // PAD: unchanged
    CHECK(d[5].state.destGuidPrefix == d[4].state.destGuidPrefix);
    CHECK(!d[6].state.haveTimestamp);
    return done("M5 info");
}

// Row: MessageReceiver.h MessageReceiver -> MessageReceiver.hpp MessageReceiver (type).
// One block per theorem of MessageReceiverInterpreterState.lean (26), against MessageReceiver::processMsg.
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::is_class<MessageReceiver>::value, "MessageReceiver is a class type");

static bool forMe(const GuidPrefix_t& who, const SubmessageDelivery& d) { return deliveredForMe(who, d); }

int main() {
    const GuidPrefix_t mine = me();
    // reset_spec / reset_deterministic / prefixUnknown_spec
    { MessageReceiver r;
      CHECK(r.getSourceGuidPrefix() == GUIDPREFIX_UNKNOWN && r.getDestGuidPrefix() == GUIDPREFIX_UNKNOWN);
      CHECK(!r.getHaveTimestamp());
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList().size() == 1);
      CHECK(r.getUnicastReplyLocatorList()[0].port == LOCATOR_PORT_INVALID);
      // deterministic: whatever came before, reset gives the same state
      CHECK(feed(r, cat(header(), cat(infoDst(90), infoTs(5)))));
      r.reset();
      MessageReceiver fresh;
      CHECK(r.getSourceGuidPrefix() == fresh.getSourceGuidPrefix() && r.getDestGuidPrefix() == fresh.getDestGuidPrefix());
      CHECK(r.getHaveTimestamp() == fresh.getHaveTimestamp());
      CHECK(r.getUnicastReplyLocatorList() == fresh.getUnicastReplyLocatorList());
      // prefixUnknown: twelve zero octets
      CHECK(GUIDPREFIX_UNKNOWN.value.size() == 12);
      for (octet o : GUIDPREFIX_UNKNOWN.value) CHECK(o == 0); }
    // process_bad_magic / readHeader_first_byte: a first octet other than 'R' drops the message
    { MessageReceiver r; Bytes m = cat(header(), user(SUBMSG_DATA)); m[0] = 'X';
      CHECK(!feed(r, m) && r.dispatched().empty() && r.deliveries().empty() && r.lastError() == ReceiverError::IncorrectHeader); }
    { MessageReceiver r; Bytes m = cat(header(), user(SUBMSG_DATA)); m[2] = 'Q';
      CHECK(!feed(r, m) && r.lastError() == ReceiverError::IncorrectHeader); }
    // readHeader_short: shorter than the 20-octet header
    for (size_t n : {size_t(0), size_t(7), size_t(19)}) {
        MessageReceiver r; Bytes m = header(); m.resize(n);
        octet a[16] = {0};
        CHECK(!r.processMsg(mine, a, m.empty() ? a : m.data(), static_cast<short>(n)) && r.lastError() == ReceiverError::TooShort);
        CHECK(r.dispatched().empty()); }
    // process_header_sets_source: version, vendor and prefix come from the header
    { MessageReceiver r; CHECK(feed(r, cat(header(40, 2, 1, 1, 2), pad())));
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);
      CHECK(r.getSourceVendorId().v[0] == 1 && r.getSourceVendorId().v[1] == 2);
      for (int i = 0; i < 12; ++i) CHECK(r.getSourceGuidPrefix().value[i] == octet(40 + i)); }
    // process_empty / process_starts_from_reset: a bare header gives the reset state plus the header's source
    { MessageReceiver r; CHECK(feed(r, cat(header(), infoDst(90))));           // dirty the state first
      CHECK(feed(r, header(60)));
      CHECK(r.dispatched().empty() && r.deliveries().empty());
      CHECK(r.getSourceGuidPrefix().value[0] == 60 && r.getDestGuidPrefix() == mine && !r.getHaveTimestamp());
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList().size() == 1); }
    // step_infoSrc: replaces exactly source version / vendor / prefix
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(infoTs(3), infoSrc(70, 2, 2, 9, 8)))));
      CHECK(r.getSourceVersion().minor == 2 && r.getSourceVendorId().v[0] == 9 && r.getSourceVendorId().v[1] == 8);
      CHECK(r.getSourceGuidPrefix().value[0] == 70 && r.getDestGuidPrefix() == mine && r.getHaveTimestamp()); }
    // step_infoDst_known / step_infoDst_unknown / step_infoDst_only
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(infoTs(4), infoDst(90)))));
      CHECK(r.getDestGuidPrefix().value[0] == 90 && !(r.getDestGuidPrefix() == mine));
      CHECK(r.getSourceGuidPrefix().value[0] == 40 && r.getTimestamp().seconds == 4); }      // only the destination changes
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(infoDst(90), infoDst(0)))));
      CHECK(r.getDestGuidPrefix() == mine); }                                                 // unknown prefix = this participant
    // step_infoTs_set / step_infoTs_invalidate
    { MessageReceiver r; CHECK(feed(r, cat(header(), infoTs(9)))); CHECK(r.getHaveTimestamp() && r.getTimestamp().seconds == 9);
      MessageReceiver q; CHECK(feed(q, cat(header(), cat(infoTs(9), infoTsInvalid())))); CHECK(!q.getHaveTimestamp() && q.getTimestamp().seconds == TIME_INVALID.seconds && q.getTimestamp().fraction == TIME_INVALID.fraction); }
    // step_infoReply: both reply lists replaced
    { std::vector<uint32_t> u = {1111, 2222}, m = {3333};
      MessageReceiver r; CHECK(feed(r, cat(header(), infoReply(u, &m))));
      CHECK(r.getUnicastReplyLocatorList().size() == 2 && r.getUnicastReplyLocatorList()[1].port == 2222);
      CHECK(r.getMulticastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList()[0].port == 3333); }
    // step_inert: PAD, user submessages and unknown kinds leave the state unchanged
    { MessageReceiver a, b;
      Bytes base = cat(header(), cat(infoDst(90), infoTs(6)));
      CHECK(feed(a, base));
      CHECK(feed(b, cat(base, cat(pad(), cat(user(SUBMSG_DATA), submsg(0x7F, 0, Bytes{1, 2}))))));
      CHECK(a.getDestGuidPrefix() == b.getDestGuidPrefix() && a.getSourceGuidPrefix() == b.getSourceGuidPrefix());
      CHECK(a.getTimestamp().seconds == b.getTimestamp().seconds && a.getHaveTimestamp() == b.getHaveTimestamp()); }
    // walk_delivery_count: exactly the user submessages reached are delivered
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(user(SUBMSG_DATA), cat(pad(), cat(user(SUBMSG_GAP), cat(user(SUBMSG_HEARTBEAT), user(SUBMSG_ACKNACK))))))));
      CHECK(r.deliveries().size() == 4 && r.dispatched().size() == 5); }
    // walk_stops_at_last: a submessage whose span reaches the end is the last; nothing is read past it
    { Bytes m = cat(header(), cat(user(SUBMSG_DATA), infoDst(90)));
      MessageReceiver r; CHECK(feed(r, m));
      CHECK(r.dispatched().size() == 2 && r.dispatched()[1].last && !r.dispatched()[0].last);
      CHECK(r.getDestGuidPrefix().value[0] == 90); }
    // walk_skip_unknown / walk_skip_pad: removing either changes neither state nor deliveries
    { Bytes tail = cat(infoDst(90), user(SUBMSG_DATA));
      MessageReceiver a, b, c; CHECK(feed(a, cat(header(), tail)));
      CHECK(feed(b, cat(header(), cat(submsg(0x7F, 0, Bytes{1, 2, 3}), tail))));
      CHECK(feed(c, cat(header(), cat(pad(), tail))));
      for (MessageReceiver* x : {&b, &c}) {
          CHECK(x->getDestGuidPrefix() == a.getDestGuidPrefix() && x->deliveries().size() == a.deliveries().size());
          CHECK(x->deliveries()[0].state.destGuidPrefix == a.deliveries()[0].state.destGuidPrefix); }
      CHECK(!b.dispatched()[0].action.handled); }
    // walk_delivers_current_state: a user submessage is delivered with the state before it
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(infoDst(90), cat(user(SUBMSG_DATA), infoDst(100))))));
      CHECK(r.deliveries().size() == 1 && r.deliveries()[0].kind == SubmessageHandler::Data);
      CHECK(r.deliveries()[0].state.destGuidPrefix.value[0] == 90); }            // not the later INFO_DST
    // infoDst_then_user: an INFO_DST before a DATA addresses that DATA; forMe_other: so it is not for me
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(infoDst(90), user(SUBMSG_DATA)))));
      CHECK(r.deliveries()[0].state.destGuidPrefix.value[0] == 90 && !forMe(mine, r.deliveries()[0])); }
    // fresh_user_forMe: right after a header a user submessage is addressed to this participant
    { MessageReceiver r; CHECK(feed(r, cat(header(), user(SUBMSG_HEARTBEAT))));
      CHECK(r.deliveries().size() == 1 && forMe(mine, r.deliveries()[0])); }
    // walk_end: no submessages, no change, no delivery
    { MessageReceiver r; CHECK(feed(r, header())); CHECK(r.deliveries().empty() && r.dispatched().empty() && r.lastError() == ReceiverError::None); }
    return done("03_MessageReceiver");
}

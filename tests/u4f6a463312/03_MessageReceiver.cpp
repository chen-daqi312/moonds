// Row: MessageReceiver.h MessageReceiver -> MessageReceiver.hpp MessageReceiver (type).
// One block per sentence of MessageReceiverInterpreterState "Source semantics".
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::is_class<MessageReceiver>::value, "MessageReceiver is a class type");
int main() {
    const GuidPrefix_t mine = me();
    // reset: unknown source prefix, the receiving participant as destination, empty reply lists, no timestamp.
    { ReceiverState s = MessageReceiver::initialState(mine);
      CHECK(s.sourceGuidPrefix == GUIDPREFIX_UNKNOWN && s.destGuidPrefix == mine);
      CHECK(s.unicastReplyLocatorList.empty() && s.multicastReplyLocatorList.empty() && !s.haveTimestamp);
      GuidPrefix_t other; other.value[0] = 99;
      CHECK(MessageReceiver::initialState(other).destGuidPrefix == other); }
    // processMsg resets first; a message without the "RTPS" magic, or shorter than a header, is dropped untouched.
    { MessageReceiver r; CHECK(feed(r, cat(header(), infoTs(4))));
      CHECK(feed(r, header(41)) && !r.getHaveTimestamp() && r.getDestGuidPrefix() == mine); }
    { MessageReceiver r; Bytes m = cat(header(), user(SUBMSG_DATA)); m[1] = 'X';
      CHECK(!feed(r, m) && r.deliveries().empty() && r.lastError() == ReceiverError::IncorrectHeader); }
    { MessageReceiver r; Bytes m = header(); m.resize(19);
      CHECK(!feed(r, m) && r.dispatched().empty() && r.lastError() == ReceiverError::TooShort); }
    // A valid header sets source version, vendor and GUID prefix.
    { MessageReceiver r; CHECK(feed(r, cat(header(50, 2, 1, 3, 4), pad())));
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);
      CHECK(r.getSourceVendorId().v[0] == 3 && r.getSourceVendorId().v[1] == 4 && r.getSourceGuidPrefix().value[11] == 61); }
    // Dispatch on kind; unknown kinds skipped by length; stop at the end / at the submessage marked last.
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(submsg(0x7E, 0, Bytes{1, 2, 3, 4}), cat(user(SUBMSG_DATA), user(SUBMSG_GAP))))));
      CHECK(r.dispatched().size() == 3 && !r.dispatched()[0].action.handled && r.deliveries().size() == 2);
      CHECK(r.dispatched().back().last); }
    // INFO_SRC replaces source; INFO_DST replaces destination (unknown = this participant); INFO_TS sets/clears
    // the timestamp; INFO_REPLY replaces reply lists; PAD changes nothing.
    { MessageReceiver r; CHECK(feed(r, cat(header(), infoSrc(70, 2, 2, 9, 8))));
      CHECK(r.getSourceGuidPrefix().value[0] == 70 && r.getSourceVersion().minor == 2 && r.getSourceVendorId().v[0] == 9); }
    { MessageReceiver r; CHECK(feed(r, cat(header(), infoDst(90)))); CHECK(r.getDestGuidPrefix().value[0] == 90);
      CHECK(feed(r, cat(header(), cat(infoDst(90), infoDst(0))))); CHECK(r.getDestGuidPrefix() == mine); }
    { MessageReceiver r; CHECK(feed(r, cat(header(), infoTs(7)))); CHECK(r.getHaveTimestamp() && r.getTimestamp().seconds == 7);
      CHECK(feed(r, cat(header(), cat(infoTs(7), infoTsInvalid())))); CHECK(!r.getHaveTimestamp()); }
    { std::vector<uint32_t> u = {10, 20}, m = {30};
      MessageReceiver r; CHECK(feed(r, cat(header(), infoReply(u, &m))));
      CHECK(r.getUnicastReplyLocatorList().size() == 2 && r.getMulticastReplyLocatorList()[0].port == 30); }
    { MessageReceiver a, b; CHECK(feed(a, cat(header(), infoTs(5)))); CHECK(feed(b, cat(header(), cat(infoTs(5), pad()))));
      ReceiverState x = a.currentState(), y = b.currentState();
      CHECK(x.sourceGuidPrefix == y.sourceGuidPrefix && x.destGuidPrefix == y.destGuidPrefix && x.haveTimestamp == y.haveTimestamp); }
    // DATA/HEARTBEAT/GAP/ACKNACK are delivered with the current state; for me only if destination is my prefix.
    { MessageReceiver r; CHECK(feed(r, cat(header(), cat(user(SUBMSG_HEARTBEAT), cat(infoDst(90), cat(infoTs(3), user(SUBMSG_ACKNACK)))))));
      CHECK(r.deliveries().size() == 2);
      CHECK(deliveredForMe(mine, r.deliveries()[0]) && !r.deliveries()[0].state.haveTimestamp);
      CHECK(!deliveredForMe(mine, r.deliveries()[1]) && r.deliveries()[1].state.haveTimestamp); }
    return done("03_MessageReceiver");
}

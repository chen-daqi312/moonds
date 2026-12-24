// Unit ub03743258c: one block per theory sentence of MessageReceiverInterface.
// Each block is tagged with the sentence it checks and the Lean theorem(s) that sentence names.
#include <climits>
#include <type_traits>
#include <utility>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;

namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
    static void stamp(MessageReceiver& r, bool have, Time_t t) { r.haveTimestamp = have; r.timestamp = t; }
    static void setUnicast(MessageReceiver& r, LocatorList_t l) { r.unicastReplyLocatorList = std::move(l); }
    static void setMulticast(MessageReceiver& r, LocatorList_t l) { r.multicastReplyLocatorList = std::move(l); }
};
}}
using A = MessageReceiverTestAccess;

// Access is checked during substitution: these detect what an outside caller can name.
template <class T, class = void> struct CanReset : std::false_type {};
template <class T> struct CanReset<T, decltype(std::declval<T&>().reset())> : std::true_type {};
template <class T, class = void> struct CanProcess : std::false_type {};
template <class T> struct CanProcess<T, decltype(std::declval<T&>().processMsg(std::declval<const GuidPrefix_t&>(),
    std::declval<const octet*>(), std::declval<const octet*>(), short(0)))> : std::true_type {};
template <class T, class = void> struct CanExtract : std::false_type {};
template <class T> struct CanExtract<T, decltype((void)std::declval<T&>().extractHeader(std::declval<CDRMessage_t*>(), std::declval<Header_t*>()))> : std::true_type {};
template <class T, class = void> struct CanSeeMsg : std::false_type {};
template <class T> struct CanSeeMsg<T, decltype((void)std::declval<T&>().msg)> : std::true_type {};
template <class T, class = void> struct CanSeeStamp : std::false_type {};
template <class T> struct CanSeeStamp<T, decltype((void)std::declval<T&>().timestamp)> : std::true_type {};

static B rtpsHeader(octet fill) { B b{'R', 'T', 'P', 'S', 2, 1, 0x01, 0x0F}; for (int i = 0; i < 12; ++i) b.push_back(octet(fill + i)); return b; }
static CDRMessage_t msgOf(const B& b) { CDRMessage_t m; m.buffer = b; m.max_size = static_cast<uint32_t>(b.size()); m.w_pos = 0; return m; }

int main() {
    using ProcessT = void (MessageReceiver::*)(const GuidPrefix_t&, const octet*, const octet*, short);

    // ---------------- Summary ----------------
    // [Interface] processMsg takes the received length as a C short.  → short_exact_iff, toShort_range
    { ProcessT p = &MessageReceiver::processMsg; CHECK(p != nullptr); CHECK(sizeof(short) == 2); }
    // [Interface] The receiver keeps per-message interpretation state: prefixes, two reply locator lists and a guarded timestamp.  → guidPrefix_length, lists_independent, timestamp_none
    { MessageReceiver r; CHECK(r.getSourceGuidPrefix().value.size() == 12 && r.getDestGuidPrefix().value.size() == 12);
      CHECK(&r.getUnicastReplyLocatorList() != &r.getMulticastReplyLocatorList()); CHECK(!r.getHaveTimestamp()); }
    // [Interface] reset and processMsg are public; the private extractHeader reports success as a bool.  → public_ops, extract_fills_only_on_success
    { CHECK(CanReset<MessageReceiver>::value && CanProcess<MessageReceiver>::value && !CanExtract<MessageReceiver>::value);
      MessageReceiver r; CDRMessage_t m = msgOf(rtpsHeader(0)); Header_t h; CHECK(A::extract(r, &m, &h) == true); }

    // ---------------- Source semantics ----------------
    // [Interface] processMsg takes the message length as a short, so a length is kept only up to 32767 bytes.  → short_exact_iff
    { for (uint32_t n : {0u, 1u, 20u, 1500u, 32767u}) CHECK(toShort(n) == int32_t(n));
      for (uint32_t n : {32768u, 40000u, 65535u}) CHECK(toShort(n) != int32_t(n));
      B d(40, 0); MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {};
      r.processMsg(gp, addr, d.data(), short(toShort(32767) > 0 ? 40 : 0)); CHECK(r.message().max_size == 40); }
    // [Interface] A length above 32767 (e.g. a 40000-byte UDP datagram) wraps to a negative value.  → short_wraps_40000
    { CHECK(toShort(40000) == -25536); CHECK(toShort(40000) < 0);
      B d(40000, 0); MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {};
      r.processMsg(gp, addr, d.data(), short(toShort(40000))); CHECK(r.message().max_size == 40000); }  // stored into uint16: wraps back
    // [Interface] Every short value lies between -32768 and 32767.  → toShort_range
    { bool ok = true; for (uint32_t n = 0; n < 200000; n += 7) { int32_t s = toShort(n); ok &= s >= SHRT_MIN && s <= SHRT_MAX; } CHECK(ok);
      CHECK(SHRT_MIN == -32768 && SHRT_MAX == 32767); }
    // [Interface] GUID prefixes (participant, source, destination) are 12 octets.  → guidPrefix_length
    { CHECK(sizeof(GuidPrefix_t().value) == 12); MessageReceiver r; GuidPrefix_t gp; gp.value.fill(9); octet addr[16] = {};
      B d = rtpsHeader(0); r.processMsg(gp, addr, d.data(), short(d.size())); CHECK(r.getDestGuidPrefix().value == gp.value); }
    // [Interface] The receiver keeps a unicast and a multicast reply locator list, separately.  → lists_independent
    { MessageReceiver r; r.reset(); Locator_t l; l.port = 7400;
      A::setUnicast(r, LocatorList_t{l, l, l}); CHECK(r.getMulticastReplyLocatorList().size() == 1);
      A::setMulticast(r, LocatorList_t{}); CHECK(r.getUnicastReplyLocatorList().size() == 3 && r.getMulticastReplyLocatorList().empty()); }
    // [Interface] The timestamp is meaningful only when haveTimestamp is set.  → timestamp_none, timestamp_some
    { MessageReceiver r; Time_t t{12, 34};
      A::stamp(r, false, t); CHECK(r.getTimestamp().seconds == TIME_INVALID.seconds && r.getTimestamp().fraction == TIME_INVALID.fraction);
      A::stamp(r, true, t); CHECK(r.getTimestamp().seconds == 12 && r.getTimestamp().fraction == 34u); }
    // [Interface] extractHeader reports success or failure as a bool: the header is filled only on success.  → extract_fills_only_on_success
    { MessageReceiver r; Header_t h; h.guidPrefix.value.fill(0x77); B bad = rtpsHeader(1); bad[1] = 'X';
      CDRMessage_t m = msgOf(bad); CHECK(!A::extract(r, &m, &h)); CHECK(h.guidPrefix.value[0] == 0x77);
      CDRMessage_t g = msgOf(rtpsHeader(1)); CHECK(A::extract(r, &g, &h)); CHECK(h.guidPrefix.value[0] == 0x77);  // CdrMessageReader: no field is parsed
      static_assert(std::is_same<decltype(A::extract(r, &g, &h)), bool>::value, "bool result"); }
    // [Interface] reset and processMsg are public, extractHeader and the state are private.  → public_ops
    { CHECK(CanReset<MessageReceiver>::value); CHECK(CanProcess<MessageReceiver>::value);
      CHECK(!CanExtract<MessageReceiver>::value); CHECK(!CanSeeMsg<MessageReceiver>::value); CHECK(!CanSeeStamp<MessageReceiver>::value); }

    // ---------------- Statement coverage ----------------
    // [Interface] reset(): public.  → public_ops
    { MessageReceiver r; r.reset(); CHECK(r.getUnicastReplyLocatorList().size() == 1); }
    // [Interface] processMsg(prefix, address, data, length): public; length is a short.  → public_ops, short_exact_iff, toShort_range
    { ProcessT p = &MessageReceiver::processMsg; MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {}; B d(8, 1);
      (r.*p)(gp, addr, d.data(), short(8)); CHECK(r.message().max_size == 8); }
    // [Interface] msg, sourceVersion, sourceVendorId: private state.  → public_ops
    { CHECK(!CanSeeMsg<MessageReceiver>::value); MessageReceiver r; CHECK(r.getSourceVersion().major == PROTOCOLVERSION.major && r.getSourceVendorId().v == VENDORID_UNKNOWN.v); }
    // [Interface] sourceGuidPrefix, destGuidPrefix: 12-octet prefixes.  → guidPrefix_length
    { MessageReceiver r; CHECK(r.getSourceGuidPrefix().value.size() == 12u && r.getDestGuidPrefix().value.size() == 12u); }
    // [Interface] unicastReplyLocatorList, multicastReplyLocatorList: two separate lists.  → lists_independent
    { MessageReceiver r; A::setUnicast(r, LocatorList_t(2)); CHECK(r.getUnicastReplyLocatorList().size() == 2 && r.getMulticastReplyLocatorList().empty()); }
    // [Interface] haveTimestamp, timestamp: the timestamp counts only when the flag is set.  → timestamp_none, timestamp_some
    { MessageReceiver r; A::stamp(r, false, Time_t{1, 1}); CHECK(r.getTimestamp().seconds == -1); A::stamp(r, true, Time_t{1, 1}); CHECK(r.getTimestamp().seconds == 1); }
    // [Interface] extractHeader(msg, H): private, returns a bool.  → extract_fills_only_on_success
    { CHECK(!CanExtract<MessageReceiver>::value); MessageReceiver r; B shortB{'R', 'T'}; CDRMessage_t m = msgOf(shortB); Header_t h; CHECK(A::extract(r, &m, &h) == false); }
    DONE();
}


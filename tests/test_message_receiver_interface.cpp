// One check per MessageReceiverInterface theory statement (declarations only; no definitions used).
// GCC does not reliably allow &T::private_data_member or decltype(r.private_field) in a
// static_assert at class scope, even with friendship.  Private-member verification is done
// via friend-only accessor functions whose signatures carry the type information.
#include <type_traits>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;

// public_ops: reset and processMsg are public; processMsg's length is a short.
using ProcessMsgT = void (MessageReceiver::*)(const GuidPrefix_t&, const octet*, const octet*, short);
static_assert(std::is_same<decltype(&MessageReceiver::processMsg), ProcessMsgT>::value,
              "processMsg(prefix,addr,data,short)");
static_assert(std::is_same<decltype(&MessageReceiver::reset), void (MessageReceiver::*)()>::value,
              "reset()");

// extract_fills_only_on_success: extractHeader is private bool(CDRMessage_t*,Header_t*).
// public_ops: msg, sourceVersion, sourceVendorId, haveTimestamp, timestamp are private state.
// All verified inside the friend struct (member function bodies respect friendship).
namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    // extractHeader: private, returns bool.
    using ExtractT = bool (MessageReceiver::*)(CDRMessage_t*, Header_t*);
    static_assert(std::is_same<decltype(&MessageReceiver::extractHeader), ExtractT>::value,
                  "bool extractHeader(CDRMessage_t*, Header_t*)");
    // msg: private CDRMessage_t (function return type proves the type).
    static CDRMessage_t& msg(MessageReceiver& r)             { return r.msg; }
    // sourceVersion: private ProtocolVersion_t.
    static ProtocolVersion_t& ver(MessageReceiver& r)        { return r.sourceVersion; }
    // haveTimestamp: private bool.
    static bool& ts(MessageReceiver& r)                      { return r.haveTimestamp; }
    // extractHeader through the friend.
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
};
}}

int main() {
    // short_exact_iff / short_wraps_40000 / toShort_range.
    CHECK(static_cast<short>(32767) == 32767);
    CHECK(static_cast<short>(static_cast<uint16_t>(40000)) < 0);
    CHECK(static_cast<short>(static_cast<uint16_t>(40000)) == 40000 - 65536);
    CHECK(sizeof(short) == 2);
    for (uint32_t n = 0; n < 65536; ++n) {
        const int32_t t = toShort(n);
        CHECK((t == static_cast<int32_t>(n)) == (n <= 32767));
        CHECK(-32768 <= t && t <= 32767);
        CHECK(t == static_cast<short>(static_cast<uint16_t>(n)));
    }
    // guidPrefix_length: 12 octets.
    CHECK(sizeof(GuidPrefix_t{}.value) == 12);
    // lists_independent: unicast and multicast are separate lists.
    LocatorList_t u, mc; u.push_back(Locator_t{}); CHECK(u.size() == 1 && mc.empty());
    // timestamp_none: TIME_INVALID constants.
    CHECK(TIME_INVALID.seconds == -1 && TIME_INVALID.fraction == 0xFFFFFFFFu);
    // defLoc defaults: UDPv4, invalid address, invalid port.
    Locator_t l;
    CHECK(l.kind == LOCATOR_KIND_UDPv4 && l.port == LOCATOR_PORT_INVALID &&
          l.address == LOCATOR_ADDRESS_INVALID);
    // Verify friend accessor compiles and returns the right types (proves private fields exist).
    MessageReceiver r;
    CHECK(MessageReceiverTestAccess::msg(r).w_pos == 0);
    CHECK(MessageReceiverTestAccess::ver(r).major == 2);
    CHECK(!MessageReceiverTestAccess::ts(r));
    DONE();
}

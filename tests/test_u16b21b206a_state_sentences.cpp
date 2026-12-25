// Unit u16b21b206a: one check per MessageReceiverState sentence.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;
static bool isDefLoc(const Locator_t& l) {
    return l.kind == LOCATOR_KIND_UDPv4 && l.port == LOCATOR_PORT_INVALID && l.address == LOCATOR_ADDRESS_INVALID;
}
static bool eqP(const GuidPrefix_t& a, const GuidPrefix_t& b) { return a.value == b.value; }
int main() {
    // Constructor: protocol version, vendor unknown, source prefix unknown, no timestamp (invalid),
    // both reply lists empty; destGuidPrefix not initialised.
    { MessageReceiver r;
      CHECK(r.getSourceVersion() == PROTOCOLVERSION && r.getSourceVendorId().v == VENDORID_UNKNOWN.v);
      CHECK(eqP(r.getSourceGuidPrefix(), GUIDPREFIX_UNKNOWN));
      CHECK(!r.getHaveTimestamp() && r.getTimestamp().seconds == TIME_INVALID.seconds &&
            r.getTimestamp().fraction == TIME_INVALID.fraction);
      CHECK(r.getUnicastReplyLocatorList().empty() && r.getMulticastReplyLocatorList().empty());
      CHECK(!r.hasDestGuidPrefix()); }
    // reset(): no field restored; one default locator (UDPv4, invalid address, invalid port) appended to
    // each list, so the lists grow by one per call.
    { MessageReceiver r; GuidPrefix_t g; g.value[0] = 5; B a(16, 0); a[15] = 1; B d{'R', 'T', 'P', 'S'};
      r.processMsg(g, a.data(), d.data(), 4);   // dest prefix set, unicast[0] has an address
      for (int k = 1; k <= 3; ++k) {
          r.reset();
          CHECK(r.getUnicastReplyLocatorList().size() == size_t(k + 1) && r.getMulticastReplyLocatorList().size() == size_t(k + 1));
          CHECK(isDefLoc(r.getUnicastReplyLocatorList().back()) && isDefLoc(r.getMulticastReplyLocatorList().back()));
      }
      CHECK(r.hasDestGuidPrefix() && eqP(r.getDestGuidPrefix(), g));          // not restored
      CHECK(r.getUnicastReplyLocatorList()[0].address[15] == 1);             // not cleared
      CHECK(r.message().w_pos == 0 && r.message().max_size == 4); }
    // processMsg: reset(), destGuidPrefix = participant prefix, address into the first unicast locator,
    // buffer = data, max_size = (uint16)length, pos = 0; nothing else changes.
    { MessageReceiver r; GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = octet(0x10 + i);
      B a(16); for (int i = 0; i < 16; ++i) a[i] = octet(i + 1); B d{'R', 'T', 'P', 'S', 2, 1, 9, 9};
      r.processMsg(g, a.data(), d.data(), static_cast<short>(d.size()));
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList().size() == 1);
      CHECK(eqP(r.getDestGuidPrefix(), g) && r.hasDestGuidPrefix());
      CHECK(B(r.getUnicastReplyLocatorList()[0].address.begin(), r.getUnicastReplyLocatorList()[0].address.end()) == a);
      CHECK(r.getUnicastReplyLocatorList()[0].kind == LOCATOR_KIND_UDPv4 && r.getUnicastReplyLocatorList()[0].port == LOCATOR_PORT_INVALID);
      CHECK(isDefLoc(r.getMulticastReplyLocatorList()[0]));
      CHECK(r.message().buffer == d && r.message().max_size == d.size() && r.message().w_pos == 0);
      // Nothing is parsed: the header bytes (version 2.1, vendor 9.9) do not reach the source fields.
      CHECK(r.getSourceVersion() == PROTOCOLVERSION && r.getSourceVendorId().v == VENDORID_UNKNOWN.v &&
            eqP(r.getSourceGuidPrefix(), GUIDPREFIX_UNKNOWN) && !r.getHaveTimestamp()); }
    // processMsg length is a short stored into the uint16 max_size.
    { MessageReceiver r; GuidPrefix_t g; B a(16, 0); B d(40000, 0);
      short len = static_cast<short>(toShort(40000));
      r.processMsg(g, a.data(), d.data(), len);
      CHECK(len < 0 && r.message().max_size == 40000 && r.message().w_pos == 0); }
    DONE();
}

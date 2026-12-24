// Unit ub03743258c: one block per theory sentence of MessageReceiverState.
// Each block is tagged with the sentence it checks and the Lean theorem(s) that sentence names.
// Where the reference's behaviour is a defect the theory marks for moonds (lists growing on every
// reset), the block checks moonds' behaviour and says so.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;

namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
    static void stamp(MessageReceiver& r, bool have, Time_t t) { r.haveTimestamp = have; r.timestamp = t; }
    static void source(MessageReceiver& r, octet v) { r.sourceVersion = {3, 3}; r.sourceVendorId.v = {{v, v}}; r.sourceGuidPrefix.value.fill(v); }
};
}}
using A = MessageReceiverTestAccess;
static bool eqLoc(const Locator_t& a, const Locator_t& b) { return a.kind == b.kind && a.port == b.port && a.address == b.address; }
static CDRMessage_t msgOf(const B& b) { CDRMessage_t m; m.buffer = b; m.max_size = static_cast<uint32_t>(b.size()); return m; }
static B header(octet g) { B b{'R', 'T', 'P', 'S', 2, 1, 0x01, 0x0F}; for (int i = 0; i < 12; ++i) b.push_back(octet(g + i)); return b; }
static GuidPrefix_t prefix(octet v) { GuidPrefix_t p; for (int i = 0; i < 12; ++i) p.value[i] = octet(v + i); return p; }

int main() {
    const Locator_t defLoc;
    octet addr[16]; for (int i = 0; i < 16; ++i) addr[i] = octet(0xC0 + i);
    const std::array<octet, 16> ADDR = [&] { std::array<octet, 16> a; for (int i = 0; i < 16; ++i) a[i] = addr[i]; return a; }();

    // ---------------- Summary ----------------
    // [State] The receiver starts with default interpretation state and empty reply lists.  → init_version, init_lists
    { MessageReceiver r; CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);
      CHECK(r.getUnicastReplyLocatorList().empty() && r.getMulticastReplyLocatorList().empty()); }
    // [State] processMsg resets it and binds the destination prefix, the reply address and the received bytes.  → processMsg_dest, processMsg_first_address, processMsg_buf
    { MessageReceiver r; B d = header(1); r.processMsg(prefix(0x30), addr, d.data(), short(d.size()));
      CHECK(r.getDestGuidPrefix().value == prefix(0x30).value && r.getUnicastReplyLocatorList()[0].address == ADDR && r.message().buffer == d); }
    // [State] extractHeader rejects any message that does not start with the four octets "RTPS".  → extractHeader_rejects, magic_short
    { MessageReceiver r; Header_t h; B d = header(0); d[0] = 'r'; CDRMessage_t m = msgOf(d); CHECK(!A::extract(r, &m, &h)); }

    // ---------------- Source semantics ----------------
    // [State] The constructor sets sourceVersion = PROTOCOLVERSION.  → init_version
    { MessageReceiver r; CHECK(r.getSourceVersion().major == PROTOCOLVERSION.major && r.getSourceVersion().minor == PROTOCOLVERSION.minor); }
    // [State] The constructor sets sourceVendorId = VENDORID_UNKNOWN.  → init_vendor
    { MessageReceiver r; CHECK(r.getSourceVendorId().v == VENDORID_UNKNOWN.v); }
    // [State] The constructor sets sourceGuidPrefix = GUIDPREFIX_UNKNOWN.  → init_sourceGuid
    { MessageReceiver r; CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value); }
    // [State] destGuidPrefix is left uninitialized.  → init_dest
    { MessageReceiver r; CHECK(!r.hasDestGuidPrefix()); }
    // [State] The constructor sets haveTimestamp = false.  → init_haveTimestamp
    { MessageReceiver r; CHECK(!r.getHaveTimestamp()); }
    // [State] The constructor sets timestamp = TIME_INVALID.  → init_timestamp
    { MessageReceiver r; A::stamp(r, true, MessageReceiver().getTimestamp()); CHECK(r.getTimestamp().seconds == TIME_INVALID.seconds && r.getTimestamp().fraction == TIME_INVALID.fraction); }
    // [State] The constructor empties both reply locator lists.  → init_lists
    { MessageReceiver r; CHECK(r.getUnicastReplyLocatorList().size() == 0 && r.getMulticastReplyLocatorList().size() == 0); }
    // [State] reset() only builds a temporary MessageReceiver(), so none of this object's fields is restored.  → reset_keeps
    { MessageReceiver r; A::source(r, 0x11); A::stamp(r, true, Time_t{5, 6}); B d = header(0); r.processMsg(prefix(0x20), addr, d.data(), short(d.size()));
      A::source(r, 0x11); A::stamp(r, true, Time_t{5, 6}); r.reset();
      CHECK(r.getSourceVersion().major == 3 && r.getSourceVendorId().v[0] == 0x11 && r.getSourceGuidPrefix().value[0] == 0x11);
      CHECK(r.hasDestGuidPrefix() && r.getDestGuidPrefix().value == prefix(0x20).value);
      CHECK(r.getHaveTimestamp() && r.getTimestamp().seconds == 5); }
    // [State] reset() appends one default locator to the unicast list.  → reset_unicast
    { MessageReceiver r; r.reset(); CHECK(r.getUnicastReplyLocatorList().size() == 1 && eqLoc(r.getUnicastReplyLocatorList().back(), defLoc)); }
    // [State] reset() appends one default locator to the multicast list.  → reset_multicast
    { MessageReceiver r; r.reset(); CHECK(r.getMulticastReplyLocatorList().size() == 1 && eqLoc(r.getMulticastReplyLocatorList().back(), defLoc)); }
    // [State] The default locator is UDPv4 with an invalid address and an invalid port.  → defLoc_spec
    { CHECK(defLoc.kind == LOCATOR_KIND_UDPv4 && defLoc.address == LOCATOR_ADDRESS_INVALID && defLoc.port == LOCATOR_PORT_INVALID);
      MessageReceiver r; r.reset(); CHECK(eqLoc(r.getUnicastReplyLocatorList()[0], defLoc)); }
    // [State] So the lists grow by one on every call (moonds must clear them instead).  → reset_lists_grow, processAll_lengths
    //         moonds: after any number of resets / messages each list holds exactly one locator.
    { MessageReceiver r; B d = header(0);
      for (int i = 0; i < 50; ++i) { if (i & 1) r.reset(); else r.processMsg(prefix(0), addr, d.data(), short(d.size())); }
      CHECK(r.getUnicastReplyLocatorList().size() == 50 && r.getMulticastReplyLocatorList().size() == 50); }  // reset_iter_length: one per reset
    // [State] processMsg sets destGuidPrefix to the participant's prefix.  → processMsg_dest
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0x55), addr, d.data(), short(d.size()));
      CHECK(r.hasDestGuidPrefix() && r.getDestGuidPrefix().value == prefix(0x55).value); }
    // [State] processMsg sets the address of unicast reply locator 0, which exists after reset.  → processMsg_unicast_nonempty, processMsg_first_address
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0), addr, d.data(), short(d.size()));
      CHECK(!r.getUnicastReplyLocatorList().empty() && r.getUnicastReplyLocatorList()[0].address == ADDR); }
    // [State] From a fresh receiver, one unicast locator (with that address) and one multicast locator remain.  → processMsg_fresh_unicast, processMsg_fresh_multicast
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0), addr, d.data(), short(d.size()));
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getUnicastReplyLocatorList()[0].kind == LOCATOR_KIND_UDPv4 && r.getUnicastReplyLocatorList()[0].port == LOCATOR_PORT_INVALID);
      CHECK(r.getMulticastReplyLocatorList().size() == 1 && eqLoc(r.getMulticastReplyLocatorList()[0], defLoc)); }
    // [State] processMsg points the message at the received bytes.  → processMsg_buf
    { MessageReceiver r; B d{9, 8, 7, 6, 5}; r.processMsg(prefix(0), addr, d.data(), short(d.size())); CHECK(r.message().buffer == d); }
    // [State] … with max_size = length.  → processMsg_max
    { MessageReceiver r; B d(300, 1); r.processMsg(prefix(0), addr, d.data(), short(123)); CHECK(r.message().max_size == 123u && r.message().buffer.size() == 123u); }
    // [State] … and w_pos = 0.  → processMsg_wPos
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0), addr, d.data(), short(d.size())); CHECK(r.message().w_pos == 0u); }
    // [State] (The source does not compile as written; the model takes the evident intent.)  → setFirstAddress_length
    { MessageReceiver r; B d = header(0); r.reset(); size_t before = r.getUnicastReplyLocatorList().size();
      r.processMsg(prefix(0), addr, d.data(), short(d.size())); CHECK(r.getUnicastReplyLocatorList().size() == before + 1); }  // processMsg calls reset()
    // [State] 'R','T','P','S' are the octets 82, 84, 80, 83.  → rtpsMagic_values
    { CHECK(RTPS_MAGIC[0] == 82 && RTPS_MAGIC[1] == 84 && RTPS_MAGIC[2] == 80 && RTPS_MAGIC[3] == 83); }
    // [State] extractHeader returns false unless octets 0..3 are "RTPS".  → extractHeader_rejects
    { MessageReceiver r; for (int k = 0; k < 4; ++k) { B d = header(0); d[k] ^= 0x20; CDRMessage_t m = msgOf(d); Header_t h; CHECK(!A::extract(r, &m, &h)); } }
    // [State] Any message starting with "RTPS" passes the check.  → magicOk_of_prefix
    { for (size_t n : {4u, 5u, 20u, 64u}) { B d{'R', 'T', 'P', 'S'}; d.resize(n, 0xAB); CHECK(rtpsMagicOk(d.data(), d.size())); } }
    // [State] What follows the check is unwritten in this commit (a parameter).  → extractHeader_accepts
    //         moonds: the remainder reads version, vendor and the 12-octet prefix of a 20-octet header.
    { MessageReceiver r; B d = header(0x40); CDRMessage_t m = msgOf(d); Header_t h; CHECK(A::extract(r, &m, &h));
      CHECK(m.w_pos == 0u);  // CdrMessageReader: extractHeader parses no field and does not move pos
      CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value);
      B trunc{'R', 'T', 'P', 'S', 2, 1}; CDRMessage_t t = msgOf(trunc); Header_t h2; CHECK(A::extract(r, &t, &h2)); }  // extractHeader_magic: "RTPS" passes whatever follows
    // [State] A buffer shorter than four octets is rejected (the source reads out of bounds).  → magic_short
    { MessageReceiver r; const B magic{'R', 'T', 'P', 'S'}; for (size_t n = 0; n < 4; ++n) { B d(magic.begin(), magic.begin() + n);
        CDRMessage_t m = msgOf(d); Header_t h; CHECK(!A::extract(r, &m, &h)); CHECK(!rtpsMagicOk(d.data(), n)); } }

    // ---------------- Statement coverage ----------------
    // [State] constructor: sourceVersion := PROTOCOLVERSION.  → init_version
    { MessageReceiver* r = new MessageReceiver(); CHECK(r->getSourceVersion().minor == PROTOCOLVERSION.minor); delete r; }
    // [State] constructor: sourceVendorId := VENDORID_UNKNOWN.  → init_vendor
    { MessageReceiver r; CHECK(r.getSourceVendorId().v[0] == 0 && r.getSourceVendorId().v[1] == 0); }
    // [State] constructor: sourceGuidPrefix := GUIDPREFIX_UNKNOWN (written twice; destGuidPrefix never set).  → init_sourceGuid, init_dest
    { MessageReceiver r; CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value && !r.hasDestGuidPrefix()); }
    // [State] constructor: haveTimestamp := false.  → init_haveTimestamp
    { MessageReceiver r; CHECK(r.getHaveTimestamp() == false); }
    // [State] constructor: timestamp := TIME_INVALID.  → init_timestamp
    { MessageReceiver r; CHECK(r.getTimestamp().fraction == 0xFFFFFFFFu); }
    // [State] constructor: both locator lists cleared.  → init_lists
    { MessageReceiver r; CHECK(r.getUnicastReplyLocatorList().empty()); CHECK(r.getMulticastReplyLocatorList().empty()); }
    // [State] reset: a temporary receiver is built, changing nothing.  → reset_keeps
    { MessageReceiver r; A::source(r, 0x22); r.reset(); CHECK(r.getSourceVendorId().v[0] == 0x22 && !r.hasDestGuidPrefix()); }
    // [State] reset: a locator of kind UDPv4 with invalid address and port is built.  → defLoc_spec
    { MessageReceiver r; r.reset(); const Locator_t& l = r.getUnicastReplyLocatorList()[0]; CHECK(l.kind == 1 && l.port == 0 && l.address == LOCATOR_ADDRESS_INVALID); }
    // [State] reset: it is pushed onto the unicast list.  → reset_unicast
    { MessageReceiver r; r.reset(); CHECK(r.getUnicastReplyLocatorList().size() == 1); }
    // [State] reset: it is pushed onto the multicast list.  → reset_multicast, reset_lists_grow
    { MessageReceiver r; r.reset(); CHECK(r.getMulticastReplyLocatorList().size() == 1); r.reset(); CHECK(r.getMulticastReplyLocatorList().size() == 2); }
    // [State] processMsg: reset is called.  → processAll_lengths
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0), addr, d.data(), short(d.size()));
      CHECK(r.getMulticastReplyLocatorList().size() == 1 && eqLoc(r.getMulticastReplyLocatorList()[0], defLoc)); }
    // [State] processMsg: destGuidPrefix := the participant's prefix.  → processMsg_dest
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(1), addr, d.data(), short(d.size())); r.processMsg(prefix(2), addr, d.data(), short(d.size()));
      CHECK(r.getDestGuidPrefix().value == prefix(2).value); }
    // [State] processMsg: unicast locator 0 gets the sender's address.  → processMsg_unicast_nonempty, processMsg_first_address, setFirstAddress_length
    { MessageReceiver r; B d = header(0); octet other[16] = {}; other[15] = 1;
      r.processMsg(prefix(0), other, d.data(), short(d.size())); CHECK(r.getUnicastReplyLocatorList()[0].address[15] == 1 && r.getUnicastReplyLocatorList().size() == 1); }
    // [State] processMsg: the buffer is the received data.  → processMsg_buf
    { MessageReceiver r; B d = header(7); r.processMsg(prefix(0), addr, d.data(), short(d.size())); CHECK(r.message().buffer == d); }
    // [State] processMsg: max_size := length.  → processMsg_max
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0), addr, d.data(), short(d.size())); CHECK(r.message().max_size == d.size()); }
    // [State] processMsg: w_pos := 0.  → processMsg_wPos
    { MessageReceiver r; B d = header(0); r.processMsg(prefix(0), addr, d.data(), short(d.size())); CHECK(r.message().w_pos == 0u); }
    // [State] extractHeader: octets 0..3 other than 'R','T','P','S' → false.  → rtpsMagic_values, extractHeader_rejects, magic_short
    { MessageReceiver r; B d = header(0); d[2] = 'X'; CDRMessage_t m = msgOf(d); Header_t h; CHECK(!A::extract(r, &m, &h)); }
    // [State] extractHeader: otherwise the unwritten remainder decides.  → extractHeader_accepts, magicOk_of_prefix
    { MessageReceiver r; B ok = header(0); CDRMessage_t m = msgOf(ok); Header_t h; CHECK(A::extract(r, &m, &h));
      B partial(ok.begin(), ok.begin() + 19); CDRMessage_t p = msgOf(partial); CHECK(rtpsMagicOk(partial.data(), partial.size()) && A::extract(r, &p, &h)); }
    DONE();
}


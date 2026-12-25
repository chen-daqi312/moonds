// Unit u3df8fa3581: one block per sentence of the MessageReceiverState theory (constructor,
// reset(), processMsg()). Each block names the theorems it exercises.
#include <array>
#include <cstring>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;

static bool isDefLocator(const Locator_t& l) {   // defLocator: UDPv4, 16 zero octets, port 0
    return l.kind == LOCATOR_KIND_UDPv4 && l.address == LOCATOR_ADDRESS_INVALID && l.port == LOCATOR_PORT_INVALID;
}
static bool sameTime(const Time_t& a, const Time_t& b) { return a.seconds == b.seconds && a.fraction == b.fraction; }
static GuidPrefix_t prefix(octet base) { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = octet(base + i); return g; }

int main() {
    // Locator constants. → defLocator_kind, defLocator_address, defLocator_port
    CHECK(LOCATOR_KIND_UDPv4 == 1 && LOCATOR_PORT_INVALID == 0 && LOCATOR_ADDRESS_INVALID.size() == 16);
    for (octet o : LOCATOR_ADDRESS_INVALID) CHECK(o == 0);

    // Sentence 1. The constructor sets sourceVersion to the protocol version, sourceVendorId to
    // unknown, sourceGuidPrefix to unknown (assigned twice), haveTimestamp to false, timestamp to
    // invalid and empties both reply-locator lists; destGuidPrefix is not initialised.
    // → init_version, init_vendor, init_srcGuid, init_destGuid, init_timestamp, init_lists
    {
        MessageReceiver r;
        CHECK(r.getSourceVersion().major == PROTOCOLVERSION.major && r.getSourceVersion().minor == PROTOCOLVERSION.minor);
        CHECK(r.getSourceVendorId().v == VENDORID_UNKNOWN.v);
        CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value);
        CHECK(!r.hasDestGuidPrefix());                                // not bound by the constructor
        CHECK(!r.getHaveTimestamp() && sameTime(r.getTimestamp(), TIME_INVALID));
        CHECK(r.getUnicastReplyLocatorList().empty() && r.getMulticastReplyLocatorList().empty());
    }

    // Sentence 2. reset() only builds and discards a temporary, so no field is restored; it then
    // appends one default locator (UDPv4, invalid address, invalid port) to each reply-locator
    // list, so the lists grow by one per call.
    // → reset_keeps, reset_lengths, reset_last, reset_prefix, reset_iter_length
    {
        MessageReceiver r;
        std::array<octet, 16> addr{}; for (int i = 0; i < 16; ++i) addr[i] = octet(200 + i);
        std::vector<octet> data = {'R', 'T', 'P', 'S', 9, 9};
        r.processMsg(prefix(0x10), addr.data(), data.data(), short(data.size()));
        // state that reset() must leave alone
        const GuidPrefix_t dest = r.getDestGuidPrefix();
        const std::vector<octet> buf = r.message().buffer;
        const uint16_t pos = r.message().w_pos, mx = r.message().max_size;
        const LocatorList_t u0 = r.getUnicastReplyLocatorList();
        const size_t n0 = u0.size(), m0 = r.getMulticastReplyLocatorList().size();
        for (size_t n = 1; n <= 5; ++n) {
            r.reset();
            CHECK(r.getDestGuidPrefix().value == dest.value && r.hasDestGuidPrefix());     // reset_keeps
            CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value && !r.getHaveTimestamp());
            CHECK(r.message().buffer == buf && r.message().w_pos == pos && r.message().max_size == mx);
            CHECK(r.getUnicastReplyLocatorList().size() == n0 + n);                       // reset_iter_length
            CHECK(r.getMulticastReplyLocatorList().size() == m0 + n);
            CHECK(isDefLocator(r.getUnicastReplyLocatorList().back()));                    // reset_last
            CHECK(isDefLocator(r.getMulticastReplyLocatorList().back()));
            CHECK(r.getUnicastReplyLocatorList()[0].address == u0[0].address);             // reset_prefix
        }
    }

    // Sentence 3. processMsg(prefix, address, data, length) calls reset(), sets destGuidPrefix to
    // the participant prefix, copies the 16 address octets into the first unicast reply locator,
    // points the message buffer at the data, stores length (a short) into the uint16 max_size and
    // sets pos to 0. Nothing is parsed yet: no other field changes.
    // → process_dest, process_msg, process_maxSize, process_maxSize_neg, process_endian,
    //   process_first_unicast, process_overwrites_index0, process_multicast, process_no_parse,
    //   process_unicast_length
    {
        MessageReceiver r;
        const Endianness_t e = r.message().msg_endian;
        std::array<octet, 16> a1{}, a2{};
        for (int i = 0; i < 16; ++i) { a1[i] = octet(1 + i); a2[i] = octet(101 + i); }
        std::vector<octet> data(100); for (size_t i = 0; i < data.size(); ++i) data[i] = octet(i);

        r.processMsg(prefix(0x40), a1.data(), data.data(), 100);
        CHECK(r.getDestGuidPrefix().value == prefix(0x40).value);                         // process_dest
        CHECK(r.message().buffer == data && r.message().w_pos == 0);                       // process_msg
        CHECK(r.message().max_size == 100);                                                // process_maxSize
        CHECK(r.message().msg_endian == e);                                                // process_endian
        CHECK(r.getUnicastReplyLocatorList().size() == 1);                                 // process_first_unicast
        CHECK(r.getUnicastReplyLocatorList()[0].address == a1 &&
              r.getUnicastReplyLocatorList()[0].kind == LOCATOR_KIND_UDPv4 &&
              r.getUnicastReplyLocatorList()[0].port == LOCATOR_PORT_INVALID);
        CHECK(r.getMulticastReplyLocatorList().size() == 1 && isDefLocator(r.getMulticastReplyLocatorList()[0]));
        CHECK(r.getSourceVersion().major == PROTOCOLVERSION.major &&                       // process_no_parse
              r.getSourceVendorId().v == VENDORID_UNKNOWN.v &&
              r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value &&
              !r.getHaveTimestamp() && sameTime(r.getTimestamp(), TIME_INVALID));

        // A second call: only index 0 is overwritten; the list keeps growing by one.
        r.processMsg(prefix(0x50), a2.data(), data.data(), 40);
        const LocatorList_t& u = r.getUnicastReplyLocatorList();
        CHECK(u.size() == 2 && u[0].address == a2 && isDefLocator(u[1]));                 // process_overwrites_index0
        CHECK(r.getMulticastReplyLocatorList().size() == 2);                               // process_multicast
        CHECK(r.message().max_size == 40 && r.message().w_pos == 0);

        // A negative short length wraps to >= 32768 in the uint16 max_size.
        std::vector<octet> big(65536, 7);
        for (int len : {-1, -100, -32768}) {
            MessageReceiver q;
            q.processMsg(prefix(0), a1.data(), big.data(), short(len));
            CHECK(q.message().max_size >= 32768 && q.message().max_size == uint16_t(len + 65536));
        }
        // A non-negative short below 32768 is stored unchanged.
        for (int len : {0, 1, 32767}) {
            MessageReceiver q;
            q.processMsg(prefix(0), a1.data(), big.data(), short(len));
            CHECK(q.message().max_size == len);
        }
    }
    DONE();
}


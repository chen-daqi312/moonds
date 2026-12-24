// One check per MessageReceiverState theory statement.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
};
}}
using A = MessageReceiverTestAccess;
static bool eqLoc(const Locator_t& a, const Locator_t& b) { return a.kind == b.kind && a.port == b.port && a.address == b.address; }

int main() {
    const Locator_t defLoc;  // UDPv4, invalid address, invalid port            defLoc_spec
    CHECK(defLoc.kind == LOCATOR_KIND_UDPv4 && defLoc.address == LOCATOR_ADDRESS_INVALID && defLoc.port == LOCATOR_PORT_INVALID);
    MessageReceiver r;
    CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);       // init_version
    CHECK(r.getSourceVendorId().v == VENDORID_UNKNOWN.v);                              // init_vendor
    CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value);                  // init_sourceGuid
    CHECK(!r.getHaveTimestamp());                                                      // init_haveTimestamp
    CHECK(r.getTimestamp().seconds == TIME_INVALID.seconds && r.getTimestamp().fraction == TIME_INVALID.fraction);  // init_timestamp / timestamp_none
    CHECK(r.getUnicastReplyLocatorList().empty() && r.getMulticastReplyLocatorList().empty());  // init_lists

    r.reset();                                                                         // reset_unicast / reset_multicast
    CHECK(r.getUnicastReplyLocatorList().size() == 1 && eqLoc(r.getUnicastReplyLocatorList()[0], defLoc));
    CHECK(r.getMulticastReplyLocatorList().size() == 1 && eqLoc(r.getMulticastReplyLocatorList()[0], defLoc));
    CHECK(r.getSourceVersion().major == 2 && !r.getHaveTimestamp());                   // reset_keeps

    GuidPrefix_t gp; for (int i = 0; i < 12; ++i) gp.value[i] = octet(0x40 + i);
    octet addr[16]; for (int i = 0; i < 16; ++i) addr[i] = octet(i == 15 ? 7 : (i >= 12 ? 192 - i : 0));
    std::vector<octet> data{'R', 'T', 'P', 'S', 2, 1, 0x01, 0x0f};
    for (int i = 0; i < 12; ++i) data.push_back(octet(0x90 + i));
    data.push_back(0xAA);
    for (int k = 0; k < 3; ++k) {  // reset_iter_length: each processMsg (via reset) adds one locator per list
        MessageReceiver q;
        for (int j = 0; j <= k; ++j) q.processMsg(gp, addr, data.data(), static_cast<short>(data.size()));
        CHECK(q.getDestGuidPrefix().value == gp.value);                                // processMsg_dest
        CHECK(q.getUnicastReplyLocatorList().size() == size_t(k + 1));                 // reset_lengths (unicast)
        CHECK(std::equal(addr, addr + 16, q.getUnicastReplyLocatorList()[0].address.begin()));  // processMsg_first_address
        CHECK(q.getMulticastReplyLocatorList().size() == size_t(k + 1) && eqLoc(q.getMulticastReplyLocatorList().back(), defLoc));  // reset_lengths / reset_last
        CHECK(q.message().buffer == data);                                             // processMsg_buf
        CHECK(q.message().max_size == data.size());                                    // processMsg_max
        CHECK(q.message().w_pos == 0);                                                 // processMsg_wPos
    }
    // extractHeader: 'R','T','P','S' = 82,84,80,83; anything else, or < 4 octets, is rejected and H untouched.
    CHECK('R' == 82 && 'T' == 84 && 'P' == 80 && 'S' == 83);                           // rtpsMagic_values
    {
        MessageReceiver q; Header_t h; h.guidPrefix.value[0] = 0x55;
        CDRMessage_t bad; bad.buffer = {'R', 'T', 'P', 'X', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        CHECK(!A::extract(q, &bad, &h) && h.guidPrefix.value[0] == 0x55);             // extractHeader_rejects
        CDRMessage_t shrt; shrt.buffer = {'R', 'T', 'P'};
        CHECK(!A::extract(q, &shrt, &h));  // octet 3 is past the bytes (reads as 0)                                              // magic_short
        CDRMessage_t ok; ok.buffer = data;
        CHECK(A::extract(q, &ok, &h));                                                 // magicOk_of_prefix / extractHeader_accepts
        CHECK(h.guidPrefix.value[0] == 0x55 && q.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value);  // no field is parsed
        CDRMessage_t four; four.buffer = {'R', 'T', 'P', 'S'}; four.w_pos = 3;
        CHECK(A::extract(q, &four, &h));                                               // extractHeader_magic / extractHeader_pos
    }
    // standalone: magic_short for every length < 4, magic_ok_prefix for any tail, and a mismatch in
    // any one of the four octets is rejected.
    for (size_t n = 0; n < 4; ++n) { std::vector<octet> b(RTPS_MAGIC.begin(), RTPS_MAGIC.begin() + n); CHECK(!rtpsMagicOk(b.data(), n)); }
    for (size_t t = 0; t < 8; ++t) { std::vector<octet> b(RTPS_MAGIC.begin(), RTPS_MAGIC.end()); b.resize(4 + t, 0xEE); CHECK(rtpsMagicOk(b.data(), b.size())); }
    for (int i = 0; i < 4; ++i) for (int v = 0; v < 256; ++v) {
        std::vector<octet> b(RTPS_MAGIC.begin(), RTPS_MAGIC.end()); b[i] = octet(v);
        CHECK(rtpsMagicOk(b.data(), 4) == (v == RTPS_MAGIC[i]));
    }
    // process_maxSize_neg: a negative short length wraps into the uint16 max_size (>= 32768).
    { std::vector<octet> big(40000, 0x5A); MessageReceiver q; q.processMsg(gp, addr, big.data(), static_cast<short>(toShort(40000)));
      CHECK(q.message().max_size == 40000 && q.message().max_size >= 32768 && q.message().buffer.size() == 40000); }
    DONE();
}

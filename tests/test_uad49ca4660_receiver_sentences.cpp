// Unit uad49ca4660 — RtpsMessageReceiver.lean (22 theorems): reset, admission, header and submessage parsing, dispatch.
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include <vector>
using namespace moonds::rtps;
using B = std::vector<octet>;

static B header(octet maj, octet min, octet v0, octet v1, octet seed) {
    B b{82, 84, 80, 83, maj, min, v0, v1};
    for (int i = 0; i < 12; ++i) b.push_back(static_cast<octet>(seed + i));
    return b;
}
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
static bool feed(MessageReceiver& r, const GuidPrefix_t& p, const octet* addr, const B& m) {
    return r.processMsg(p, addr, m.data(), static_cast<short>(m.size()));
}
static bool isDefaultLocator(const Locator_t& l) {
    return l.kind == LOCATOR_KIND_UDPv4 && l.port == 0 && l.address == LOCATOR_ADDRESS_INVALID;
}
static bool isReset(const MessageReceiver& r) {
    return r.getSourceVersion() == PROTOCOLVERSION && r.getDestVersion() == PROTOCOLVERSION &&
           r.getSourceVendorId() == VENDORID_UNKNOWN && r.getSourceGuidPrefix() == GUIDPREFIX_UNKNOWN &&
           r.getDestGuidPrefix() == GUIDPREFIX_UNKNOWN && !r.getHaveTimestamp() &&
           r.getTimestamp().seconds == -1 && r.getTimestamp().fraction == 0xFFFFFFFFu &&
           r.getUnicastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList().size() == 1 &&
           isDefaultLocator(r.getUnicastReplyLocatorList()[0]) && isDefaultLocator(r.getMulticastReplyLocatorList()[0]);
}

int main() {
    GuidPrefix_t part; for (int i = 0; i < 12; ++i) part.value[i] = static_cast<octet>(0x90 + i);
    octet addr[16]; for (int i = 0; i < 16; ++i) addr[i] = static_cast<octet>(i + 1);
    const B good = header(2, 1, 0x01, 0x0F, 0x30);

    // A receiver whose state was changed by an admitted message.
    MessageReceiver r; CHECK(feed(r, part, addr, good));
    CHECK(!isReset(r));
    r.reset();
    // reset_versions: both versions 2.1, vendor {0,0}.
    CHECK(r.getSourceVersion() == PROTOCOLVERSION && r.getDestVersion() == PROTOCOLVERSION && r.getSourceVendorId() == VENDORID_UNKNOWN);
    CHECK(PROTOCOLVERSION.major == 2 && PROTOCOLVERSION.minor == 1);
    // reset_prefixes: both prefixes 12 zero octets.
    CHECK(r.getSourceGuidPrefix() == GUIDPREFIX_UNKNOWN && r.getDestGuidPrefix() == GUIDPREFIX_UNKNOWN && sizeof(GuidPrefix_t) == 12);
    // reset_timestamp: no timestamp, TIME_INVALID.
    CHECK(!r.getHaveTimestamp() && r.getTimestamp().seconds == -1 && r.getTimestamp().fraction == 0xFFFFFFFFu);
    // reset_locators: exactly one default UDPv4 locator in each list.
    CHECK(r.getUnicastReplyLocatorList().size() == 1 && isDefaultLocator(r.getUnicastReplyLocatorList()[0]));
    CHECK(r.getMulticastReplyLocatorList().size() == 1 && isDefaultLocator(r.getMulticastReplyLocatorList()[0]));
    // reset_ignores_prior: a fresh receiver and a used one agree after reset.
    { MessageReceiver fresh; fresh.reset(); CHECK(isReset(fresh) && isReset(r)); }
    // reset_idempotent: reset twice is reset once; the lists do not grow.
    r.reset(); r.reset(); CHECK(isReset(r));

    // beginMsg_too_short: under 20 octets is rejected and nothing changes.
    { MessageReceiver t; CHECK(feed(t, part, addr, good));
      B shortMsg(good.begin(), good.begin() + 19);
      CHECK(!feed(t, part, addr, shortMsg) && t.lastError() == ReceiverError::TooShort);
      CHECK(t.getDestGuidPrefix() == part && t.getSourceGuidPrefix().value[0] == 0x30);  // state kept
      CHECK(!t.processMsg(part, addr, good.data(), 0) && t.lastError() == ReceiverError::TooShort); }
    // readHeader_bad_magic.
    { B bad = good; bad[0] = 'X'; Header_t h; ReceiverError e;
      CHECK(!readRtpsHeader(2, bad.data(), bad.size(), &h, &e) && e == ReceiverError::IncorrectHeader);
      MessageReceiver t; CHECK(!feed(t, part, addr, bad) && t.lastError() == ReceiverError::IncorrectHeader); }
    // readHeader_version_unsupported: major above destVersion.major.
    { B v3 = header(3, 0, 0, 0, 0); Header_t h; ReceiverError e;
      CHECK(!readRtpsHeader(2, v3.data(), v3.size(), &h, &e) && e == ReceiverError::VersionUnsupported);
      MessageReceiver t; CHECK(!feed(t, part, addr, v3) && t.lastError() == ReceiverError::VersionUnsupported);
      B v1 = header(1, 9, 0, 0, 0); CHECK(readRtpsHeader(2, v1.data(), v1.size(), &h, &e)); }
    // readHeader_ok: version, vendor and 12-octet prefix (trailing octets ignored).
    { B m = cat(header(2, 4, 0xAA, 0xBB, 0x50), B{1, 2, 3}); Header_t h; ReceiverError e;
      CHECK(readRtpsHeader(2, m.data(), m.size(), &h, &e) && e == ReceiverError::None);
      CHECK(h.version.major == 2 && h.version.minor == 4 && h.vendorId.v[0] == 0xAA && h.vendorId.v[1] == 0xBB);
      for (int i = 0; i < 12; ++i) CHECK(h.guidPrefix.value[i] == 0x50 + i); }
    // beginMsg_sets_state: dest prefix = participant, sender address = unicast locator 0, header = source.
    { MessageReceiver t; CHECK(feed(t, part, addr, header(2, 3, 0x01, 0x10, 0x60)));
      CHECK(t.getDestGuidPrefix() == part);
      const Locator_t& u = t.getUnicastReplyLocatorList()[0];
      CHECK(t.getUnicastReplyLocatorList().size() == 1 && u.kind == LOCATOR_KIND_UDPv4 && u.port == 0);
      for (int i = 0; i < 16; ++i) CHECK(u.address[i] == addr[i]);
      CHECK(isDefaultLocator(t.getMulticastReplyLocatorList()[0]));
      CHECK(t.getSourceVersion().major == 2 && t.getSourceVersion().minor == 3);
      CHECK(t.getSourceVendorId().v[0] == 0x01 && t.getSourceVendorId().v[1] == 0x10);
      CHECK(t.getSourceGuidPrefix().value[0] == 0x60 && t.getSourceGuidPrefix().value[11] == 0x6B); }

    // endian_bit0: bit 0 set = little, clear = big.
    for (int f = 0; f < 256; ++f) CHECK(endianOfFlags(static_cast<octet>(f)) == ((f & 1) ? LITTLEEND : BIGEND));
    // readSubmsgHeader_short: fewer than 4 octets left.
    { B b{1, 2, 3, 4, 5}; SubmessageHeaderView h; size_t n; ReceiverError e;
      CHECK(!readSubmsgHeader(b.data(), b.size(), 2, &h, &n, &e) && e == ReceiverError::SubmsgHeaderTooShort);
      CHECK(!readSubmsgHeader(b.data(), b.size(), 9, &h, &n, &e) && e == ReceiverError::SubmsgHeaderTooShort); }
    // readSubmsgHeader_ok / readSubmsgHeader_pos: id, flags, length in the flag's order; 4 octets consumed.
    { B b{0, 0, 0x07, 0x00, 0x01, 0x02, 0x07, 0x01, 0x01, 0x02};
      SubmessageHeaderView h; size_t n; ReceiverError e;
      CHECK(readSubmsgHeader(b.data(), b.size(), 2, &h, &n, &e) && h.id == 7 && h.flags == 0 && h.length == 0x0102 && h.endian == BIGEND && n == 6);
      CHECK(readSubmsgHeader(b.data(), b.size(), 6, &h, &n, &e) && h.flags == 1 && h.length == 0x0201 && h.endian == LITTLEEND && n == 10); }
    // step_length_invalid: a body running past the end is rejected.
    { B b{0x15, 0x00, 0x00, 0x05, 1, 2, 3, 4}; SubmessageHeaderView h; size_t bo, n; ReceiverError e;
      CHECK(!stepSubmessage(b.data(), b.size(), 0, &h, &bo, &n, &e) && e == ReceiverError::SubmsgLengthInvalid);
      MessageReceiver t; CHECK(!feed(t, part, addr, cat(good, b)) && t.lastError() == ReceiverError::SubmsgLengthInvalid); }
    // step_progress / step_in_bounds: pos + 4 <= next = body + length <= len.
    { B b{0x01, 0x00, 0x00, 0x00, 0x15, 0x01, 0x03, 0x00, 7, 8, 9};
      size_t pos = 0;
      while (pos < b.size()) {
          SubmessageHeaderView h; size_t bo, n; ReceiverError e;
          CHECK(stepSubmessage(b.data(), b.size(), pos, &h, &bo, &n, &e));
          CHECK(pos + 4 <= n && n == bo + h.length && n <= b.size());
          pos = n;
      }
      CHECK(pos == b.size()); }
    // dispatch_known: the ten handled ids.
    CHECK((dispatchSubmessage(0x15) == SubmessageAction{true, SubmessageHandler::Data}));
    CHECK((dispatchSubmessage(0x08) == SubmessageAction{true, SubmessageHandler::Gap}));
    CHECK((dispatchSubmessage(0x06) == SubmessageAction{true, SubmessageHandler::AckNack}));
    CHECK((dispatchSubmessage(0x07) == SubmessageAction{true, SubmessageHandler::Heartbeat}));
    CHECK((dispatchSubmessage(0x01) == SubmessageAction{true, SubmessageHandler::Pad}));
    CHECK((dispatchSubmessage(0x0e) == SubmessageAction{true, SubmessageHandler::InfoDst}));
    CHECK((dispatchSubmessage(0x0c) == SubmessageAction{true, SubmessageHandler::InfoSrc}));
    CHECK((dispatchSubmessage(0x09) == SubmessageAction{true, SubmessageHandler::InfoTs}));
    CHECK((dispatchSubmessage(0x0f) == SubmessageAction{true, SubmessageHandler::InfoReply}));
    CHECK((dispatchSubmessage(0x0d) == SubmessageAction{true, SubmessageHandler::InfoReplyIp4}));
    // dispatch_frag_skipped: NACK_FRAG, HEARTBEAT_FRAG, DATA_FRAG.
    CHECK(!dispatchSubmessage(0x12).handled && !dispatchSubmessage(0x13).handled && !dispatchSubmessage(0x16).handled);
    // dispatch_large_skipped: every id above 0x16.
    for (uint32_t i = 0x17; i < 0x200; ++i) CHECK(!dispatchSubmessage(i).handled);
    // skip_lands_on_next: a skipped submessage moves the cursor to the next one.
    { B subs{0x16, 0x00, 0x00, 0x02, 0xAB, 0xCD,          // DATA_FRAG, skipped by its 2-octet length
             0x01, 0x01, 0x00, 0x00};                     // PAD, little-endian, empty
      MessageReceiver t; CHECK(feed(t, part, addr, cat(good, subs)));
      const auto& d = t.dispatched();
      CHECK(d.size() == 2 && !d[0].action.handled && d[0].body == 24);
      CHECK(d.size() == 2 && skipTo(d[0].body, d[0].header) == 26 && d[1].header.id == 0x01 && d[1].body == 30 && d[1].action.handled); }
    DONE();
}

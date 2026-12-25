// Unit u2ce3915a26 — RtpsMessageReceiver sentences (22 theorems).
// One check block per theorem of RtpsMessageReceiver.lean (MessageReceiver.h semantics).
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;

namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static void dirty(MessageReceiver& r, octet v) {
        r.sourceVersion = {v, v}; r.destVersion = {v, v}; r.sourceVendorId.v = {{v, v}};
        r.sourceGuidPrefix.value.fill(v); r.destGuidPrefix.value.fill(v);
        r.haveDestGuidPrefix = true; r.haveTimestamp = true;
        r.timestamp = Time_t{int32_t(v), uint32_t(v)};
        Locator_t l; l.port = v; l.address.fill(v);
        r.unicastReplyLocatorList.assign(3, l); r.multicastReplyLocatorList.assign(2, l);
    }
    static Time_t rawTimestamp(const MessageReceiver& r) { return r.timestamp; }
};
}}
using A = moonds::rtps::MessageReceiverTestAccess;

static bool eqLoc(const Locator_t& a, const Locator_t& b) {
    return a.kind == b.kind && a.port == b.port && a.address == b.address;
}
static bool sameState(const MessageReceiver& a, const MessageReceiver& b) {
    auto eqList = [](const LocatorList_t& x, const LocatorList_t& y) {
        if (x.size() != y.size()) return false;
        for (size_t i = 0; i < x.size(); ++i) if (!eqLoc(x[i], y[i])) return false;
        return true;
    };
    Time_t ta = A::rawTimestamp(a), tb = A::rawTimestamp(b);
    return a.getSourceVersion() == b.getSourceVersion() && a.getDestVersion() == b.getDestVersion() &&
           a.getSourceVendorId() == b.getSourceVendorId() && a.getSourceGuidPrefix() == b.getSourceGuidPrefix() &&
           a.getDestGuidPrefix() == b.getDestGuidPrefix() && a.getHaveTimestamp() == b.getHaveTimestamp() &&
           ta.seconds == tb.seconds && ta.fraction == tb.fraction &&
           eqList(a.getUnicastReplyLocatorList(), b.getUnicastReplyLocatorList()) &&
           eqList(a.getMulticastReplyLocatorList(), b.getMulticastReplyLocatorList());
}
static B rtpsMsg(octet maj, octet mi, octet v0, octet v1, octet pfxStart, const B& extra = {}) {
    B b{'R', 'T', 'P', 'S', maj, mi, v0, v1};
    for (int i = 0; i < 12; ++i) b.push_back(octet(pfxStart + i));
    b.insert(b.end(), extra.begin(), extra.end());
    return b;
}

int main() {
    // reset_versions: both protocol versions 2.1; source vendor id (0,0).
    { MessageReceiver r; A::dirty(r, 7); r.reset();
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);
      CHECK(r.getDestVersion().major == 2 && r.getDestVersion().minor == 1);
      CHECK(r.getSourceVendorId().v[0] == 0 && r.getSourceVendorId().v[1] == 0); }

    // reset_prefixes: both guid prefixes are 12 zero octets; haveDestGuidPrefix false.
    { MessageReceiver r; A::dirty(r, 9); r.reset();
      CHECK(r.getSourceGuidPrefix().value.size() == 12);
      for (octet o : r.getSourceGuidPrefix().value) CHECK(o == 0);
      for (octet o : r.getDestGuidPrefix().value) CHECK(o == 0);
      CHECK(!r.hasDestGuidPrefix()); }

    // reset_timestamp: haveTimestamp false; raw timestamp = TIME_INVALID (-1, 0xffffffff).
    { MessageReceiver r; A::dirty(r, 3); r.reset();
      CHECK(!r.getHaveTimestamp());
      CHECK(A::rawTimestamp(r).seconds == -1 && A::rawTimestamp(r).fraction == 0xFFFFFFFFu); }

    // reset_locators: exactly one default UDPv4 locator (port 0, all-zero address) in each list.
    { MessageReceiver r; A::dirty(r, 5); r.reset(); const Locator_t defLoc;
      CHECK(defLoc.kind == LOCATOR_KIND_UDPv4 && defLoc.port == 0 && defLoc.address == LOCATOR_ADDRESS_INVALID);
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && eqLoc(r.getUnicastReplyLocatorList()[0], defLoc));
      CHECK(r.getMulticastReplyLocatorList().size() == 1 && eqLoc(r.getMulticastReplyLocatorList()[0], defLoc)); }

    // reset_ignores_prior: reset s = reset t for different prior states.
    { MessageReceiver s, t; A::dirty(s, 1); A::dirty(t, 200); s.reset(); t.reset();
      CHECK(sameState(s, t));
      MessageReceiver fresh; CHECK(sameState(s, fresh)); }

    // reset_idempotent: a second reset changes nothing; lists do not grow.
    { MessageReceiver r; A::dirty(r, 11); r.reset(); MessageReceiver once; once.reset();
      r.reset();
      CHECK(sameState(r, once));
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getMulticastReplyLocatorList().size() == 1); }

    // beginMsg_too_short: fewer than 20 octets -> TooShort; state unchanged.
    { for (int len = 0; len < 20; ++len) {
          MessageReceiver r; A::dirty(r, 4); MessageReceiver before; A::dirty(before, 4);
          B data = rtpsMsg(2, 1, 0, 0, 0); data.resize(size_t(len));
          octet addr[16] = {}; GuidPrefix_t gp; gp.value.fill(0xBB);
          CHECK(!r.processMsg(gp, addr, len ? data.data() : nullptr, short(len)));
          CHECK(r.lastError() == ReceiverError::TooShort);
          CHECK(sameState(r, before));
      } }

    // readHeader_bad_magic: no "RTPS" magic -> IncorrectHeader; H is not modified.
    { Header_t h; h.guidPrefix.value.fill(0x55); ReceiverError e = ReceiverError::None;
      B bad = rtpsMsg(2, 1, 0, 0, 0); bad[0] = 'r';
      CHECK(!readRtpsHeader(2, bad.data(), bad.size(), &h, &e));
      CHECK(e == ReceiverError::IncorrectHeader && h.guidPrefix.value[0] == 0x55);
      MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {};
      CHECK(!r.processMsg(gp, addr, bad.data(), short(bad.size())));
      CHECK(r.lastError() == ReceiverError::IncorrectHeader); }

    // readHeader_version_unsupported: major > destVersion.major -> VersionUnsupported.
    { Header_t h; ReceiverError e = ReceiverError::None;
      B v3 = rtpsMsg(3, 0, 0, 0, 0);
      CHECK(!readRtpsHeader(2, v3.data(), v3.size(), &h, &e) && e == ReceiverError::VersionUnsupported);
      B v99 = rtpsMsg(99, 0, 0, 0, 0);
      MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {};
      CHECK(!r.processMsg(gp, addr, v99.data(), short(v99.size())));
      CHECK(r.lastError() == ReceiverError::VersionUnsupported);
      B v1 = rtpsMsg(1, 9, 0, 0, 0);
      CHECK(readRtpsHeader(2, v1.data(), v1.size(), &h, &e) && e == ReceiverError::None); }

    // readHeader_ok: version, vendor id and 12-octet prefix are parsed; trailing ignored.
    { Header_t h; ReceiverError e = ReceiverError::IncorrectHeader;
      B d = rtpsMsg(2, 3, 0x01, 0x0F, 0x10, B{0xEE, 0xEE});
      CHECK(readRtpsHeader(2, d.data(), d.size(), &h, &e) && e == ReceiverError::None);
      CHECK(h.version.major == 2 && h.version.minor == 3);
      CHECK(h.vendorId.v[0] == 0x01 && h.vendorId.v[1] == 0x0F);
      for (int i = 0; i < 12; ++i) CHECK(h.guidPrefix.value[size_t(i)] == octet(0x10 + i)); }

    // beginMsg_sets_state: dest prefix = participant, unicast[0] = sender, header = source.
    { octet addr[16]; for (int i = 0; i < 16; ++i) addr[i] = octet(0xC0 + i);
      GuidPrefix_t gp; gp.value.fill(0x42); B d = rtpsMsg(2, 4, 0x01, 0x0F, 0x20);
      MessageReceiver r; A::dirty(r, 6);
      CHECK(r.processMsg(gp, addr, d.data(), short(d.size())));
      CHECK(r.hasDestGuidPrefix() && r.getDestGuidPrefix() == gp);
      CHECK(r.getUnicastReplyLocatorList().size() == 1);
      for (int i = 0; i < 16; ++i) CHECK(r.getUnicastReplyLocatorList()[0].address[size_t(i)] == addr[i]);
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 4);
      CHECK(r.getSourceVendorId().v[0] == 0x01 && r.getSourceVendorId().v[1] == 0x0F);
      for (int i = 0; i < 12; ++i) CHECK(r.getSourceGuidPrefix().value[size_t(i)] == octet(0x20 + i)); }

    // endian_bit0: flags bit 0 set -> LITTLEEND, clear -> BIGEND.
    { CHECK(endianOfFlags(0x01) == LITTLEEND && endianOfFlags(0x03) == LITTLEEND);
      CHECK(endianOfFlags(0x00) == BIGEND && endianOfFlags(0x02) == BIGEND);
      B le{0x07, 0x01, 0x1C, 0x00}, be{0x07, 0x00, 0x00, 0x1C};
      SubmessageHeaderView h; size_t nx;
      CHECK(readSubmsgHeader(le.data(), le.size(), 0, &h, &nx, nullptr) && h.endian == LITTLEEND && h.length == 0x1C);
      CHECK(readSubmsgHeader(be.data(), be.size(), 0, &h, &nx, nullptr) && h.endian == BIGEND && h.length == 0x1C); }

    // readSubmsgHeader_short: fewer than 4 remaining octets -> SubmsgHeaderTooShort.
    { B b{0x06, 0x01, 0x00, 0x20, 0x00, 0x00};
      for (size_t pos = 3; pos <= 7; ++pos) {
          ReceiverError e = ReceiverError::None; SubmessageHeaderView h; size_t nx;
          CHECK(!readSubmsgHeader(b.data(), b.size(), pos, &h, &nx, &e));
          CHECK(e == ReceiverError::SubmsgHeaderTooShort);
      }
      CHECK(readSubmsgHeader(b.data(), b.size(), 2, nullptr, nullptr, nullptr)); }

    // readSubmsgHeader_ok: at pos=bs, reads id, flags, decU16, endian; nx = pos+4.
    { B b{0xAA, 0xBB, 0xCC, 0x06, 0x01, 0x20, 0x00};
      SubmessageHeaderView h; size_t nx = 0; ReceiverError e = ReceiverError::TooShort;
      CHECK(readSubmsgHeader(b.data(), b.size(), 3, &h, &nx, &e) && e == ReceiverError::None);
      CHECK(h.id == 0x06 && h.flags == 0x01 && h.endian == LITTLEEND);
      CHECK(h.length == decU16(LITTLEEND, 0x20, 0x00) && h.length == 0x0020 && nx == 7);
      CHECK(decU16(BIGEND, 0x01, 0x02) == 0x0102 && decU16(LITTLEEND, 0x01, 0x02) == 0x0201); }

    // step_length_invalid: a body past the message end -> SubmsgLengthInvalid.
    { B b{0x07, 0x00, 0x00, 0x08, 1, 2, 3, 4, 5, 6};
      ReceiverError e = ReceiverError::None;
      CHECK(!stepSubmessage(b.data(), b.size(), 0, nullptr, nullptr, nullptr, &e));
      CHECK(e == ReceiverError::SubmsgLengthInvalid);
      B m = rtpsMsg(2, 1, 0, 0, 0, b);
      MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {};
      CHECK(!r.processMsg(gp, addr, m.data(), short(m.size())));
      CHECK(r.lastError() == ReceiverError::SubmsgLengthInvalid); }

    // readSubmsgHeader_pos: a successful header read consumes exactly 4 octets.
    { B b(40, 0); b[10] = 0x07; b[11] = 0x03; b[12] = 0x1C; b[13] = 0x00;
      for (size_t pos = 0; pos + 4 <= b.size(); pos += 5) {
          size_t nx = 0; CHECK(readSubmsgHeader(b.data(), b.size(), pos, nullptr, &nx, nullptr));
          CHECK(nx == pos + 4);
      } }

    // step_progress: pos + 4 <= next and next = body + length.
    { B b{0x07, 0x00, 0x00, 0x00,  0x15, 0x01, 0x03, 0x00, 9, 9, 9};
      SubmessageHeaderView h; size_t body = 0, next = 0;
      CHECK(stepSubmessage(b.data(), b.size(), 0, &h, &body, &next, nullptr));
      CHECK(next == 4 && body == 4 && next == body + h.length);
      CHECK(stepSubmessage(b.data(), b.size(), 4, &h, &body, &next, nullptr));
      CHECK(body == 8 && h.length == 3 && next == 11 && next >= 4 + 4); }

    // step_in_bounds: a successful step never leaves the message end.
    { B b{0x06, 0x00, 0x00, 0x04, 1, 2, 3, 4};
      size_t next = 0; CHECK(stepSubmessage(b.data(), b.size(), 0, nullptr, nullptr, &next, nullptr));
      CHECK(next == b.size()); }

    // dispatch_known: the ten handled ids reach their handlers.
    { struct { uint32_t id; SubmessageHandler h; } k[] = {
          {0x15, SubmessageHandler::Data}, {0x08, SubmessageHandler::Gap}, {0x06, SubmessageHandler::AckNack},
          {0x07, SubmessageHandler::Heartbeat}, {0x01, SubmessageHandler::Pad}, {0x0e, SubmessageHandler::InfoDst},
          {0x0c, SubmessageHandler::InfoSrc}, {0x09, SubmessageHandler::InfoTs}, {0x0f, SubmessageHandler::InfoReply},
          {0x0d, SubmessageHandler::InfoReplyIp4}};
      B subs;
      for (auto& e : k) {
          SubmessageAction a = dispatchSubmessage(e.id); CHECK(a.handled && a.handler == e.h);
          subs.insert(subs.end(), {octet(e.id), 0x01, 0x00, 0x00});
      }
      B m = rtpsMsg(2, 1, 0, 0, 0, subs);
      MessageReceiver r; GuidPrefix_t gp; octet addr[16] = {};
      CHECK(r.processMsg(gp, addr, m.data(), short(m.size())));
      CHECK(r.dispatched().size() == 10);
      for (size_t i = 0; i < 10 && i < r.dispatched().size(); ++i)
          CHECK(r.dispatched()[i].action.handled && r.dispatched()[i].action.handler == k[i].h); }

    // dispatch_frag_skipped: NACK_FRAG 0x12, HEARTBEAT_FRAG 0x13, DATA_FRAG 0x16 are skipped.
    { CHECK(!dispatchSubmessage(0x12).handled && !dispatchSubmessage(0x13).handled && !dispatchSubmessage(0x16).handled);
      CHECK(SUBMSG_NACK_FRAG == 0x12 && SUBMSG_HEARTBEAT_FRAG == 0x13 && SUBMSG_DATA_FRAG == 0x16); }

    // dispatch_large_skipped: every id above 0x16 is skipped.
    { for (uint32_t i = 0x17; i < 0x200; ++i) CHECK(!dispatchSubmessage(i).handled);
      CHECK(!dispatchSubmessage(0xFFFFFFFFu).handled); }

    // skip_lands_on_next: skipTo(body, h) = body + h.length = next.
    { B b{0x06, 0x00, 0x00, 0x04, 1, 2, 3, 4};
      SubmessageHeaderView h; size_t body = 0, next = 0;
      CHECK(stepSubmessage(b.data(), b.size(), 0, &h, &body, &next, nullptr));
      CHECK(skipTo(body, h) == next && skipTo(body, h) == body + h.length); }

    DONE();
}

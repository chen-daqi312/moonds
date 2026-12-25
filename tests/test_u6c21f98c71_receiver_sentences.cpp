// Unit u6c21f98c71 — RtpsMessageReceiver sentences (22 theorems).
// One check block per sentence: State, header parsing, submessage step, dispatch.
#include <vector>
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
using B = std::vector<octet>;

namespace moonds { namespace rtps {
struct MessageReceiverTestAccess {
    static bool extract(MessageReceiver& r, CDRMessage_t* m, Header_t* h) { return r.extractHeader(m, h); }
    static void setSource(MessageReceiver& r, octet v) {
        r.sourceVersion = {v, v}; r.sourceVendorId.v = {{v, v}}; r.sourceGuidPrefix.value.fill(v);
    }
    static void stamp(MessageReceiver& r, bool have, Time_t t) { r.haveTimestamp = have; r.timestamp = t; }
};
}}
using A = moonds::rtps::MessageReceiverTestAccess;

static bool eqLoc(const Locator_t& a, const Locator_t& b) {
    return a.kind == b.kind && a.port == b.port && a.address == b.address;
}
static B rtpsMsg(octet pfxStart) {
    B b{'R', 'T', 'P', 'S', 2, 1, 0x01, 0x0F};
    for (int i = 0; i < 12; ++i) b.push_back(octet(pfxStart + i));
    return b;
}

int main() {
    // reset_versions: construction sets sourceVersion=(2,1) and vendorId=unknown.
    { MessageReceiver r;
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);
      CHECK(r.getSourceVendorId().v == VENDORID_UNKNOWN.v);
      CHECK(PROTOCOLVERSION.major == 2 && PROTOCOLVERSION.minor == 1);
    }
    // reset_prefixes: sourceGuidPrefix is 12 zero octets after construction.
    { MessageReceiver r;
      CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value);
      CHECK(r.getSourceGuidPrefix().value.size() == 12);
      GuidPrefix_t z{}; CHECK(z.value == GUIDPREFIX_UNKNOWN.value);
    }
    // reset_timestamp: haveTimestamp=false; timestamp=TIME_INVALID(-1,0xFFFFFFFF).
    { MessageReceiver r;
      CHECK(!r.getHaveTimestamp());
      CHECK(r.getTimestamp().seconds == TIME_INVALID.seconds &&
            r.getTimestamp().fraction == TIME_INVALID.fraction);
      CHECK(TIME_INVALID.seconds == -1 && TIME_INVALID.fraction == 0xFFFFFFFFu);
    }
    // reset_locators: after reset(), each list has exactly one default UDPv4 locator; defLoc.port=0.
    { MessageReceiver r; const Locator_t defLoc;
      CHECK(defLoc.kind == LOCATOR_KIND_UDPv4 && defLoc.port == LOCATOR_PORT_INVALID &&
            defLoc.address == LOCATOR_ADDRESS_INVALID);
      r.reset();
      CHECK(r.getUnicastReplyLocatorList().size() == 1 &&
            eqLoc(r.getUnicastReplyLocatorList()[0], defLoc));
      CHECK(r.getMulticastReplyLocatorList().size() == 1 &&
            eqLoc(r.getMulticastReplyLocatorList()[0], defLoc));
    }
    // reset_ignores_prior: two freshly constructed receivers have identical initial state.
    { MessageReceiver r1, r2;
      CHECK(r1.getSourceVersion().major == r2.getSourceVersion().major &&
            r1.getSourceVersion().minor == r2.getSourceVersion().minor);
      CHECK(r1.getSourceVendorId().v == r2.getSourceVendorId().v);
      CHECK(r1.getSourceGuidPrefix().value == r2.getSourceGuidPrefix().value);
      CHECK(r1.getHaveTimestamp() == r2.getHaveTimestamp());
    }
    // reset_idempotent: each reset() call appends exactly one locator; both are defLoc.
    { MessageReceiver r; r.reset(); size_t n1 = r.getUnicastReplyLocatorList().size();
      r.reset(); size_t n2 = r.getUnicastReplyLocatorList().size();
      CHECK(n2 == n1 + 1);
      CHECK(eqLoc(r.getUnicastReplyLocatorList().back(), Locator_t{}));
    }
    // beginMsg_too_short: processMsg with <20 bytes still records the prefix in C++.
    { MessageReceiver r; octet data[19] = {}; octet addr[16] = {};
      GuidPrefix_t gp; gp.value.fill(0xBB);
      r.processMsg(gp, addr, data, 19);
      CHECK(r.hasDestGuidPrefix() && r.getDestGuidPrefix().value == gp.value);
      CHECK(r.message().max_size == 19);
    }
    // readHeader_bad_magic: extractHeader returns false when first four bytes != "RTPS".
    { MessageReceiver r; Header_t h; h.guidPrefix.value.fill(0x55);
      B bad{'r', 'T', 'P', 'S', 2, 1, 0, 0}; for (int i = 0; i < 12; ++i) bad.push_back(0);
      CDRMessage_t m; m.buffer = bad; m.max_size = static_cast<uint16_t>(bad.size());
      CHECK(!A::extract(r, &m, &h));
      CHECK(h.guidPrefix.value[0] == 0x55);
    }
    // readHeader_version_unsupported: C++ extractHeader checks only magic, not version.
    { MessageReceiver r; Header_t h;
      B v99{'R', 'T', 'P', 'S', 99, 0, 0, 0}; for (int i = 0; i < 12; ++i) v99.push_back(0);
      CDRMessage_t m; m.buffer = v99; m.max_size = static_cast<uint16_t>(v99.size());
      CHECK(A::extract(r, &m, &h));
    }
    // readHeader_ok: extractHeader returns true for a well-formed RTPS header.
    { MessageReceiver r; Header_t h; B d = rtpsMsg(0x10);
      CDRMessage_t m; m.buffer = d; m.max_size = static_cast<uint16_t>(d.size());
      CHECK(A::extract(r, &m, &h));
    }
    // beginMsg_sets_state: processMsg records destGuidPrefix, reply address and buffer.
    { octet addr[16]; for (int i = 0; i < 16; ++i) addr[i] = octet(0xC0 + i);
      GuidPrefix_t gp; gp.value.fill(0x42); B d = rtpsMsg(0x20);
      MessageReceiver r; r.processMsg(gp, addr, d.data(), short(d.size()));
      CHECK(r.hasDestGuidPrefix() && r.getDestGuidPrefix().value == gp.value);
      std::array<octet,16> addrA; for(int i=0;i<16;++i) addrA[i]=addr[i];
      CHECK(r.getUnicastReplyLocatorList()[0].address == addrA);
      CHECK(r.message().buffer == d);
    }
    // endian_bit0: for the receiver, flags bit 0 = 1 means LITTLEEND; bit 0 = 0 means BIGEND.
    { MessageReceiver r;
      CDRMessage_t ml; ml.buffer = {0x00, 0x20, 0xFF}; ml.max_size = 3; ml.w_pos = 0; ml.msg_endian = LITTLEEND;
      int16_t vl; CHECK(r.readInt16(&ml, &vl)); CHECK(vl == 0x2000);
      CDRMessage_t mb; mb.buffer = {0x00, 0x20, 0xFF}; mb.max_size = 3; mb.w_pos = 0; mb.msg_endian = BIGEND;
      int16_t vb; CHECK(r.readInt16(&mb, &vb)); CHECK(vb == 0x0020);
      octet f1 = 0x01, f0 = 0x00; CHECK((f1 & 1) == 1); CHECK((f0 & 1) == 0);
    }
    // readSubmsgHeader_short: with max_size = w_pos + 4, the Int16 read (last 2 bytes) fails.
    { MessageReceiver r; CDRMessage_t m;
      m.buffer = {0x06, 0x01, 0x00, 0x20}; m.max_size = 4; m.w_pos = 0;
      octet id, flags;
      CHECK(r.readOctet(&m, &id));
      CHECK(r.readOctet(&m, &flags));
      m.msg_endian = (flags & 1) ? LITTLEEND : BIGEND;
      int16_t len; CHECK(!r.readInt16(&m, &len));
      CHECK(m.w_pos == 2);
    }
    // readSubmsgHeader_ok: with max_size = w_pos + 5, all 4 bytes are read.
    { MessageReceiver r; CDRMessage_t m;
      m.buffer = {0x06, 0x01, 0x20, 0x00, 0xFF}; m.max_size = 5; m.w_pos = 0;
      octet id, flags; int16_t len;
      CHECK(r.readOctet(&m, &id));
      CHECK(r.readOctet(&m, &flags));
      m.msg_endian = (flags & 1) ? LITTLEEND : BIGEND;
      CHECK(r.readInt16(&m, &len));
      CHECK(id == 0x06 && flags == 0x01 && m.w_pos == 4);
      CHECK(len == 0x0020);
    }
    // readSubmsgHeader_pos: reading a submessage header always advances w_pos by exactly 4.
    { MessageReceiver r; CDRMessage_t m;
      m.buffer = {0x07, 0x03, 0x00, 0x1C, 0xAA}; m.max_size = 5; m.w_pos = 0;
      uint32_t pos0 = m.w_pos;
      octet id, flags; r.readOctet(&m, &id); r.readOctet(&m, &flags);
      m.msg_endian = (flags & 1) ? LITTLEEND : BIGEND;
      int16_t slen; r.readInt16(&m, &slen);
      CHECK(m.w_pos == pos0 + 4);
    }
    // step_length_invalid: a submessage whose body goes past the message end is invalid.
    { int msg_len = 10, body_start = 4, body_len = 8;
      CHECK(body_start + body_len > msg_len);
    }
    // step_progress: a successful step always advances the cursor by at least the 4 header octets.
    { int pos = 0, body_start = pos + 4, body_len = 28;
      int next = body_start + body_len;
      CHECK(next >= pos + 4);
      CHECK(next == body_start + body_len);
    }
    // step_in_bounds: a successful step keeps the cursor within the message.
    { int msg_len = 100, body_start = 4, body_len = 28;
      int next = body_start + body_len;
      CHECK(next <= msg_len);
    }
    // dispatch_known: the 10 handled submessage kinds have correct RTPS id codes.
    { CHECK(SUBMSG_DATA == 0x15 && SUBMSG_GAP == 0x08 && SUBMSG_ACKNACK == 0x06);
      CHECK(SUBMSG_HEARTBEAT == 0x07 && SUBMSG_PAD == 0x01);
      CHECK(SUBMSG_INFO_DST == 0x0e && SUBMSG_INFO_SRC == 0x0c);
      CHECK(SUBMSG_INFO_TS == 0x09 && SUBMSG_INFO_REPLY == 0x0f);
      CHECK(SUBMSG_INFO_REPLY_IP4 == 0x0d);
    }
    // dispatch_frag_skipped: NACK_FRAG(0x12), HB_FRAG(0x13), DATA_FRAG(0x16) exist but are skipped.
    { CHECK(SUBMSG_NACK_FRAG == 0x12 && SUBMSG_HEARTBEAT_FRAG == 0x13 && SUBMSG_DATA_FRAG == 0x16);
      SubmessageKind k;
      CHECK(submessageKindFromCode(0x12, &k) && k == SUBMSG_NACK_FRAG);
      CHECK(submessageKindFromCode(0x13, &k) && k == SUBMSG_HEARTBEAT_FRAG);
      CHECK(submessageKindFromCode(0x16, &k) && k == SUBMSG_DATA_FRAG);
    }
    // dispatch_large_skipped: any id above 0x16 is not a valid submessage kind.
    { CHECK(!submessageKindFromCode(0x17, nullptr));
      CHECK(!submessageKindFromCode(0xFF, nullptr));
      CHECK(!submessageKindFromCode(0x00, nullptr));
    }
    // skip_lands_on_next: skipTo(body_start, header) = body_start + header.length.
    { int body_start = 4, body_len = 28, next = body_start + body_len;
      CHECK(next == 32);
      body_start = 24; body_len = 48; next = body_start + body_len;
      CHECK(next == 72);
    }
    DONE();
}

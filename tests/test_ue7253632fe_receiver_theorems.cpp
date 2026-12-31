// Unit ue7253632fe — MessageReceiver.lean, one block per theorem (44), against MessageReceiver.cpp.
#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include <vector>
using namespace moonds::rtps;
using B = std::vector<octet>;
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
static B hdr(octet ma = 2, octet mi = 1, octet v0 = 0x0F, octet v1 = 0x10, octet pf0 = 0xA0) {
    B h{82, 84, 80, 83, ma, mi, v0, v1};
    for (int i = 0; i < 12; ++i) h.push_back(octet(pf0 + i));
    return h;
}
// One submessage: id, flags, length in the flags' byte order, body.
static B subm(octet id, octet flags, const B& body, int len = -1) {
    uint16_t n = len < 0 ? uint16_t(body.size()) : uint16_t(len);
    B s{id, flags};
    if (flags & 1) { s.push_back(octet(n)); s.push_back(octet(n >> 8)); }
    else { s.push_back(octet(n >> 8)); s.push_back(octet(n)); }
    return cat(s, body);
}
static B be32(uint32_t v) { return B{octet(v >> 24), octet(v >> 16), octet(v >> 8), octet(v)}; }
static B le32(uint32_t v) { return B{octet(v), octet(v >> 8), octet(v >> 16), octet(v >> 24)}; }
static GuidPrefix_t part() { GuidPrefix_t p; for (int i = 0; i < 12; ++i) p.value[i] = octet(0x40 + i); return p; }
static bool run(MessageReceiver& r, const B& m) {
    octet addr[16]; for (int i = 0; i < 16; ++i) addr[i] = octet(0x70 + i);
    return r.processMsg(part(), addr, m.data(), short(m.size()));
}
int main() {
    // rtpsHdrSize_eq / readHeader_field_decompose: 4 + 2 + 2 + 12 = 20 octets, and a bare header is consumed whole
    CHECK(4 + 2 + 2 + 12 == 20 && RTPSMESSAGE_HEADER_SIZE == 20);
    { MessageReceiver r; B m = hdr(); CHECK(run(r, m)); CHECK(r.message().w_pos == 20 && r.dispatched().empty()); }
    // subHdrSize_eq / readSubHdr_field_decompose: kind (1) + flags (1) + length (2) = 4 octets
    { B m = cat(hdr(), subm(0x15, 0, B(6, 9))); SubmessageHeaderView h; size_t body = 0, next = 0; ReceiverError e;
      CHECK(stepSubmessage(m.data(), m.size(), 20, &h, &body, &next, &e));
      CHECK(body == 24 && next == 30 && h.id == 0x15 && h.flags == 0 && h.length == 6); }
    // rtpsMagic_length: 4 octets "RTPS"
    CHECK(RTPS_MAGIC.size() == 4 && RTPS_MAGIC[0] == 0x52 && RTPS_MAGIC[1] == 0x54 && RTPS_MAGIC[2] == 0x50 && RTPS_MAGIC[3] == 0x53);
    // reset_haveTimestamp, reset_sourceVersion_len, reset_sourceGuidPrefix_len, resetState_wf
    { MessageReceiver r; octet addr[16] = {0}; B m = cat(hdr(), subm(9, 1, B(8, 1))); CHECK(run(r, m)); CHECK(r.getHaveTimestamp());
      r.reset(); (void)addr;
      CHECK(!r.getHaveTimestamp());                                                      // reset_haveTimestamp
      CHECK(sizeof(r.getSourceVersion()) == 2);                                          // reset_sourceVersion_len
      CHECK(r.getSourceGuidPrefix().value.size() == 12);                                 // reset_sourceGuidPrefix_len
      CHECK(sizeof(r.getSourceVersion()) == 2 && r.getSourceVendorId().v.size() == 2 &&  // resetState_wf
            r.getSourceGuidPrefix().value.size() == 12 && r.getDestGuidPrefix().value.size() == 12 &&
            sizeof(r.getTimestamp()) == 8);
      CHECK(r.getSourceGuidPrefix().value == GUIDPREFIX_UNKNOWN.value && r.getDestGuidPrefix().value == GUIDPREFIX_UNKNOWN.value); }
    // readHeader_cursor_advance / processMsg_reads_header_first: first submessage header read at +20, body at +24
    { MessageReceiver r; CHECK(run(r, cat(hdr(), subm(1, 0, B())))); CHECK(r.dispatched().size() == 1 && r.dispatched()[0].body == 24); }
    // readHeader_checks_magic: a good magic is accepted, a bad one is IncorrectHeader
    { Header_t H; ReceiverError e; B g = hdr(); CHECK(readRtpsHeader(2, g.data(), g.size(), &H, &e));
      B bad = hdr(); bad[3] = 'X'; CHECK(!readRtpsHeader(2, bad.data(), bad.size(), &H, &e) && e == ReceiverError::IncorrectHeader);
      MessageReceiver r; CHECK(!run(r, cat(bad, subm(1, 0, B()))) && r.lastError() == ReceiverError::IncorrectHeader); }
    // readHeader_min_buf: fewer than 20 octets fails, 20 passes
    for (size_t n = 0; n < 20; ++n) { MessageReceiver r; B m = hdr(); m.resize(n); octet a[16] = {0};
        CHECK(!r.processMsg(part(), a, m.empty() ? a : m.data(), short(n)) && r.lastError() == ReceiverError::TooShort); }
    { MessageReceiver r; CHECK(run(r, hdr())); }
    // readHeader_sourceVersion_width, readHeader_guidPrefix_width: 2 version octets, 12 prefix octets are populated
    { MessageReceiver r; CHECK(run(r, cat(hdr(2, 1, 0x0F, 0x10, 0xA0), subm(1, 0, B()))));
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1 && sizeof(ProtocolVersion_t) == 2);
      CHECK(r.getSourceVendorId().v[0] == 0x0F && r.getSourceVendorId().v[1] == 0x10);
      for (int i = 0; i < 12; ++i) CHECK(r.getSourceGuidPrefix().value[i] == octet(0xA0 + i)); }
    // minProcMsgLen_eq / processMsg_min_len: 24 = header + one submessage header; a 24-octet message is processed
    { MessageReceiver r; B m = cat(hdr(), subm(1, 0, B())); CHECK(m.size() == 24 && run(r, m) && r.dispatched().size() == 1); }
    for (size_t extra = 1; extra < 4; ++extra) {   // 21..23 octets: not even one submessage header remains
        MessageReceiver r; B m = hdr(); m.resize(20 + extra, 0); CHECK(!run(r, m) && r.lastError() == ReceiverError::SubmsgHeaderTooShort); }
    // readSubHdr_cursor_advance: next submessage header begins 4 + length octets later
    { MessageReceiver r; CHECK(run(r, cat(cat(hdr(), subm(1, 0, B(3, 0))), subm(1, 0, B()))));
      CHECK(r.dispatched().size() == 2 && r.dispatched()[1].body == 20 + 4 + 3 + 4); }
    // parseSubKind_*: the kind byte selects the handler
    struct { octet id; SubmessageHandler h; } kinds[] = {{0x15, SubmessageHandler::Data}, {0x07, SubmessageHandler::Heartbeat},
        {0x06, SubmessageHandler::AckNack}, {0x08, SubmessageHandler::Gap}, {0x01, SubmessageHandler::Pad},
        {0x0e, SubmessageHandler::InfoDst}, {0x0c, SubmessageHandler::InfoSrc}, {0x09, SubmessageHandler::InfoTs},
        {0x0f, SubmessageHandler::InfoReply}, {0x0d, SubmessageHandler::InfoReplyIp4}};
    for (auto& k : kinds) { SubmessageAction a = dispatchSubmessage(k.id); CHECK(a.handled && a.handler == k.h); }
    CHECK(!dispatchSubmessage(0x7F).handled && !dispatchSubmessage(0x13).handled);   // UNKNOWN is skipped
    // handler_cursor_advance_eq_length, readSub{Data,HB,Gap,AN,Pad,InfoDst,InfoSrc,InfoReply}_cursor
    for (auto& k : kinds) for (octet fl : {octet(0), octet(1)}) for (int len : {0, 3, 8, 30}) {
        if (k.id == 0x0e && len < 12) continue;
        MessageReceiver r; B body(len, 0);
        CHECK(run(r, cat(cat(hdr(), subm(k.id, fl, body)), subm(1, 0, B()))));
        CHECK(r.dispatched().size() == 2); CHECK(r.dispatched()[0].body == 24);
        CHECK(r.dispatched()[1].body - r.dispatched()[0].body == size_t(len) + 4);
        CHECK(r.dispatched()[0].header.length == len); }
    // readSubInfoTS_sets_haveTimestamp / infoTs_inv_flag_clears: haveTimestamp = !inv_flag; payload is 8 octets
    CHECK(8 == 4 + 4);
    { MessageReceiver r; CHECK(run(r, cat(hdr(), subm(9, 0, cat(be32(5), be32(0x80000000u)))))); CHECK(r.getHaveTimestamp());
      CHECK(r.getTimestamp().seconds == 5 && r.getTimestamp().fraction == 0x80000000u); }
    { MessageReceiver r; CHECK(run(r, cat(hdr(), subm(9, 1, cat(le32(6), le32(7)))))); CHECK(r.getHaveTimestamp());
      CHECK(r.getTimestamp().seconds == 6 && r.getTimestamp().fraction == 7); }
    { MessageReceiver r; CHECK(run(r, cat(cat(hdr(), subm(9, 0, B(8, 1))), subm(9, 2, B())))); CHECK(!r.getHaveTimestamp()); }   // INV clears
    { MessageReceiver r; CHECK(run(r, cat(hdr(), subm(9, 2, B())))); CHECK(!r.getHaveTimestamp()); }
    // infoDstPayloadSize_eq / infoDst_guidPrefix_len: INFO_DST replaces destGuidPrefix with 12 octets
    { MessageReceiver r; B pf; for (int i = 0; i < 12; ++i) pf.push_back(octet(0x20 + i));
      CHECK(run(r, cat(hdr(), subm(0x0e, 0, pf))));
      CHECK(r.getDestGuidPrefix().value.size() == 12);
      for (int i = 0; i < 12; ++i) CHECK(r.getDestGuidPrefix().value[i] == octet(0x20 + i)); }
    // readSubInfoSrc_cursor (state): INFO_SRC updates sourceVersion, sourceVendorId, sourceGuidPrefix
    { MessageReceiver r; B body{0, 0, 0, 0, 2, 2, 0x31, 0x32}; for (int i = 0; i < 12; ++i) body.push_back(octet(0x50 + i));
      CHECK(run(r, cat(hdr(), subm(0x0c, 0, body))));
      CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 2);
      CHECK(r.getSourceVendorId().v[0] == 0x31 && r.getSourceVendorId().v[1] == 0x32);
      for (int i = 0; i < 12; ++i) CHECK(r.getSourceGuidPrefix().value[i] == octet(0x50 + i)); }
    // readSubInfoReply_cursor (state): INFO_REPLY populates the unicast list, and the multicast list with its flag
    { MessageReceiver r; B loc = cat(cat(be32(1), be32(7400)), B(16, 0)); loc[8 + 15] = 9;
      B uni = cat(be32(1), loc), mc = cat(be32(2), cat(loc, loc));
      CHECK(run(r, cat(hdr(), subm(0x0f, 2, cat(uni, mc)))));
      CHECK(r.getUnicastReplyLocatorList().size() == 1 && r.getUnicastReplyLocatorList()[0].port == 7400 &&
            r.getUnicastReplyLocatorList()[0].address[15] == 9);
      CHECK(r.getMulticastReplyLocatorList().size() == 2); }
    // parse_loop_bound: each iteration consumes at least 4 octets, so at most (len - 20) / 4 submessages
    { MessageReceiver r; B m = hdr(); for (int i = 0; i < 25; ++i) m = cat(m, subm(1, 0, B()));
      CHECK(run(r, m)); CHECK(r.dispatched().size() <= (m.size() - 20) / 4 && r.dispatched().size() == 25); }
    // cursor_monotone: the dispatched bodies never move backwards
    { MessageReceiver r; B m = hdr(); for (int i = 0; i < 6; ++i) m = cat(m, subm(0x07, i & 1, B(i)));
      CHECK(run(r, m)); size_t prev = 0; for (auto& d : r.dispatched()) { CHECK(d.body >= prev); prev = d.body; } }
    // last_flag_implies_stop: a failing submessage stops the loop and the cursor stays within the buffer
    { MessageReceiver r; B m = cat(cat(hdr(), subm(1, 0, B())), subm(0x15, 0, B(4, 0), 40));
      CHECK(!run(r, m) && r.lastError() == ReceiverError::SubmsgLengthInvalid);
      CHECK(r.message().w_pos <= m.size() && r.dispatched().size() == 1); }
    DONE();
}

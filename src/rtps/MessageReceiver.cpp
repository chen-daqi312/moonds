// moonds — RTPS message receiver state (clean-room; behaviour from .einsteinOS/theory.md,
// MessageReceiverState).
#include "moonds/rtps/MessageReceiver.hpp"

#include <algorithm>
#include <cstring>

namespace moonds {
namespace rtps {

namespace {
// The octet at an absolute index; 0 past the bytes held.
octet byteAt(const CDRMessage_t* m, uint64_t i) { return i < m->buffer.size() ? m->buffer[i] : octet(0); }
// Bounded-read test: false when pos + n >= max_size (non-strict, so the last n octets never fit).
bool canRead(const CDRMessage_t* m, uint32_t n) { return static_cast<uint64_t>(m->w_pos) + n < m->max_size; }
}  // namespace

MessageReceiver::MessageReceiver() { reset(); }

MessageReceiver::~MessageReceiver() {
    unicastReplyLocatorList.clear();
    multicastReplyLocatorList.clear();
}

void MessageReceiver::reset() {
    // reset_versions: both protocol versions 2.1, vendor id unknown {0,0}.
    sourceVersion = PROTOCOLVERSION;
    destVersion = PROTOCOLVERSION;
    sourceVendorId = VENDORID_UNKNOWN;
    // reset_prefixes: both guid prefixes are 12 zero octets (no destination bound).
    sourceGuidPrefix = GUIDPREFIX_UNKNOWN;
    destGuidPrefix = GUIDPREFIX_UNKNOWN;
    haveDestGuidPrefix = false;
    // reset_timestamp: no timestamp, value TIME_INVALID.
    haveTimestamp = false;
    timestamp = TIME_INVALID;
    // reset_locators: each reply list is exactly one default UDPv4 locator (invalid address/port).
    // The lists are replaced, not appended to, so reset ignores the prior state (reset_ignores_prior)
    // and reset(reset(s)) == reset(s) (reset_idempotent).
    Locator_t defLoc;
    defLoc.kind = LOCATOR_KIND_UDPv4;
    defLoc.address = LOCATOR_ADDRESS_INVALID;
    defLoc.port = LOCATOR_PORT_INVALID;
    unicastReplyLocatorList.assign(1, defLoc);
    multicastReplyLocatorList.assign(1, defLoc);
}

ReceiverState MessageReceiver::initialState(const GuidPrefix_t& me) {
    ReceiverState s;
    // reset_spec: source prefix unknown (12 zero octets), version 2.1, vendor unknown ...
    s.sourceVersion = PROTOCOLVERSION;
    s.sourceVendorId = VENDORID_UNKNOWN;
    s.sourceGuidPrefix = GUIDPREFIX_UNKNOWN;
    // ... the receiving participant as destination ...
    s.destGuidPrefix = me;
    // ... empty reply locator lists ...
    s.unicastReplyLocatorList.clear();
    s.multicastReplyLocatorList.clear();
    // ... and no timestamp. reset_deterministic: nothing here reads earlier state.
    s.haveTimestamp = false;
    s.timestamp = TIME_INVALID;
    return s;
}

bool readRtpsHeader(octet destMajor, const octet* buf, size_t len, Header_t* H, ReceiverError* err) {
    auto fail = [err](ReceiverError e) { if (err != nullptr) *err = e; return false; };
    // readHeader_bad_magic: without 'R','T','P','S' (and the 8 octets the match needs) the
    // header is incorrect.
    if (buf == nullptr || len < 8 || !rtpsMagicOk(buf, len)) return fail(ReceiverError::IncorrectHeader);
    // readHeader_version_unsupported: a major version above destVersion.major is refused.
    if (buf[4] > destMajor) return fail(ReceiverError::VersionUnsupported);
    // readHeader_ok: version (major, minor), vendor (2 octets), prefix (up to 12 octets).
    Header_t h;
    h.version.major = buf[4];
    h.version.minor = buf[5];
    h.vendorId.v = {{buf[6], buf[7]}};
    const size_t pfx = std::min<size_t>(12, len - 8);
    std::copy(buf + 8, buf + 8 + pfx, h.guidPrefix.value.begin());
    if (H != nullptr) *H = h;
    if (err != nullptr) *err = ReceiverError::None;
    return true;
}

bool readSubmsgHeader(const octet* buf, size_t len, size_t pos, SubmessageHeaderView* h, size_t* next,
                      ReceiverError* err) {
    // readSubmsgHeader_short: fewer than 4 octets remain.
    if (buf == nullptr || pos > len || len - pos < 4) {
        if (err != nullptr) *err = ReceiverError::SubmsgHeaderTooShort;
        return false;
    }
    // readSubmsgHeader_ok / endian_bit0: id, flags, then the length in the flags' byte order.
    SubmessageHeaderView v;
    v.id = buf[pos];
    v.flags = buf[pos + 1];
    v.endian = endianOfFlags(v.flags);
    v.length = decU16(v.endian, buf[pos + 2], buf[pos + 3]);
    if (h != nullptr) *h = v;
    // readSubmsgHeader_pos: exactly 4 octets consumed.
    if (next != nullptr) *next = pos + 4;
    if (err != nullptr) *err = ReceiverError::None;
    return true;
}

bool stepSubmessage(const octet* buf, size_t len, size_t pos, SubmessageHeaderView* h, size_t* body,
                    size_t* next, ReceiverError* err) {
    SubmessageHeaderView v;
    size_t p = 0;
    if (!readSubmsgHeader(buf, len, pos, &v, &p, err)) return false;
    // step_length_invalid: the body may not run past the message end.
    if (p + v.length > len) {
        if (err != nullptr) *err = ReceiverError::SubmsgLengthInvalid;
        return false;
    }
    // step_progress / step_in_bounds: pos + 4 <= next = body + length <= len.
    if (h != nullptr) *h = v;
    if (body != nullptr) *body = p;
    if (next != nullptr) *next = p + v.length;
    if (err != nullptr) *err = ReceiverError::None;
    return true;
}

SubmessageAction dispatchSubmessage(uint32_t id) {
    SubmessageAction a;
    a.handled = true;
    switch (id) {
        case SUBMSG_DATA:           a.handler = SubmessageHandler::Data; break;
        case SUBMSG_GAP:            a.handler = SubmessageHandler::Gap; break;
        case SUBMSG_ACKNACK:        a.handler = SubmessageHandler::AckNack; break;
        case SUBMSG_HEARTBEAT:      a.handler = SubmessageHandler::Heartbeat; break;
        case SUBMSG_PAD:            a.handler = SubmessageHandler::Pad; break;
        case SUBMSG_INFO_DST:       a.handler = SubmessageHandler::InfoDst; break;
        case SUBMSG_INFO_SRC:       a.handler = SubmessageHandler::InfoSrc; break;
        case SUBMSG_INFO_TS:        a.handler = SubmessageHandler::InfoTs; break;
        case SUBMSG_INFO_REPLY:     a.handler = SubmessageHandler::InfoReply; break;
        case SUBMSG_INFO_REPLY_IP4: a.handler = SubmessageHandler::InfoReplyIp4; break;
        default:                    a = SubmessageAction{};  // dispatch_frag_skipped / _large_skipped
    }
    return a;
}

bool MessageReceiver::processMsg(const GuidPrefix_t& participantguidprefix, const octet* address,
                                 const octet* data, short length) {
    const uint16_t n = static_cast<uint16_t>(length);
    // beginMsg_too_short: rejected before reset, so the state is left as it was.
    if (data == nullptr || n < RTPSMESSAGE_HEADER_SIZE) {
        lastErr = ReceiverError::TooShort;
        return false;
    }
    reset();
    dispatchedList.clear();
    deliveryList.clear();
    haveReplyLocators = false;  // RxState.reset me: no reply locators until an INFO_REPLY
    // beginMsg_sets_state: destination is the local participant, the sender address is the
    // first unicast reply locator.
    participantGuidPrefix = participantguidprefix;
    destGuidPrefix = participantguidprefix;
    haveDestGuidPrefix = true;
    if (address != nullptr) std::copy(address, address + 16, unicastReplyLocatorList[0].address.begin());
    msg.buffer.assign(data, data + n);
    msg.max_size = n;
    msg.w_pos = 0;
    // The header becomes the source state.
    Header_t h;
    if (!extractHeader(&msg, &h)) return false;  // lastErr set by extractHeader
    sourceVersion = h.version;
    sourceVendorId = h.vendorId;
    sourceGuidPrefix = h.guidPrefix;
    // Submessage loop: each step advances by at least 4 octets (step_progress), so it ends.
    dispatchedList.clear();
    size_t pos = msg.w_pos;
    while (pos < n) {
        DispatchedSubmessage d;
        size_t next = 0;
        if (!stepSubmessage(msg.buffer.data(), n, pos, &d.header, &d.body, &next, &lastErr)) return false;
        msg.msg_endian = d.header.endian;
        d.action = dispatchSubmessage(d.header.id);
        // A skipped submessage lands on the next one (skip_lands_on_next); a handled one is
        // consumed over the same span.
        pos = d.action.handled ? next : skipTo(d.body, d.header);
        // The submessage whose span reaches the end of the message is the one marked last.
        d.last = pos >= n;
        dispatchedList.push_back(d);
        // A user submessage is delivered with the state the INFO_* submessages before it produced
        // (walk_delivers_current_state); delivery happens before its own step, which changes nothing.
        if (d.action.handled && isUserSubmessage(d.action.handler)) {
            SubmessageDelivery dv;
            dv.kind = d.action.handler;
            dv.index = dispatchedList.size() - 1;
            dv.state = currentState();
            deliveryList.push_back(dv);
        }
        applySubmessage(d);
        msg.w_pos = static_cast<uint32_t>(pos);
        // walk_stops_at_last: nothing after a submessage marked last is interpreted.
        if (d.last) break;
    }
    lastErr = ReceiverError::None;
    return true;
}

void MessageReceiver::applySubmessage(const DispatchedSubmessage& d) {
    if (!d.action.handled) return;
    const octet* b = msg.buffer.data() + d.body;
    const size_t n = d.header.length;
    const Endianness_t e = d.header.endian;
    auto u32 = [&](const octet* q) -> uint32_t {
        return e == BIGEND ? (uint32_t(q[0]) << 24 | uint32_t(q[1]) << 16 | uint32_t(q[2]) << 8 | q[3])
                           : (uint32_t(q[3]) << 24 | uint32_t(q[2]) << 16 | uint32_t(q[1]) << 8 | q[0]);
    };
    switch (d.action.handler) {
        case SubmessageHandler::InfoDst:  // payload: the 12-octet GUID prefix
            if (n < 12) return;
            std::copy(b, b + 12, destGuidPrefix.value.begin());
            // An unknown (all-zero) prefix means "the receiving participant" (step_infoDst_unknown).
            if (destGuidPrefix == GUIDPREFIX_UNKNOWN) destGuidPrefix = participantGuidPrefix;
            haveDestGuidPrefix = true;
            break;
        case SubmessageHandler::InfoSrc:  // payload: 4 unused, version 2, vendor 2, prefix 12
            if (n < 20) return;
            sourceVersion.major = b[4];
            sourceVersion.minor = b[5];
            sourceVendorId.v = {{b[6], b[7]}};
            std::copy(b + 8, b + 20, sourceGuidPrefix.value.begin());
            break;
        case SubmessageHandler::InfoTs:  // INV flag (bit 1): haveTimestamp = false; else 8 octets are read
            if (d.header.flags & 2u) {
                haveTimestamp = false;
                timestamp = TIME_INVALID;
            } else if (n >= 8) {
                timestamp.seconds = static_cast<int32_t>(u32(b));
                timestamp.fraction = u32(b + 4);
                haveTimestamp = true;
            }
            break;
        case SubmessageHandler::InfoReply: {  // unicast list, then (multicast flag, bit 1) the multicast list
            auto readList = [&](size_t* off, LocatorList_t* out) -> bool {
                if (n < *off + 4) return false;
                const uint32_t count = u32(b + *off);
                if (count > (n - *off - 4) / 24) return false;
                LocatorList_t l;
                size_t o = *off + 4;
                for (uint32_t i = 0; i < count; ++i, o += 24) {
                    Locator_t loc;
                    loc.kind = static_cast<int32_t>(u32(b + o));
                    loc.port = u32(b + o + 4);
                    std::copy(b + o + 8, b + o + 24, loc.address.begin());
                    l.push_back(loc);
                }
                *out = l;
                *off = o;
                return true;
            };
            size_t off = 0;
            if (!readList(&off, &unicastReplyLocatorList)) return;
            // INFO_REPLY replaces the reply lists: without the multicast flag the multicast list is empty.
            if (d.header.flags & 2u) readList(&off, &multicastReplyLocatorList);
            else multicastReplyLocatorList.clear();
            haveReplyLocators = true;
            break;
        }
        default:  // DATA, GAP, ACKNACK, HEARTBEAT, PAD, INFO_REPLY_IP4: consumed by their length only
            break;
    }
}

ReceiverState MessageReceiver::currentState() const {
    ReceiverState st;
    st.sourceVersion = sourceVersion;
    st.sourceVendorId = sourceVendorId;
    st.sourceGuidPrefix = sourceGuidPrefix;
    st.destGuidPrefix = destGuidPrefix;
    // Reply lists count only once an INFO_REPLY of this message set them; before that they are empty.
    if (haveReplyLocators) {
        st.unicastReplyLocatorList = unicastReplyLocatorList;
        st.multicastReplyLocatorList = multicastReplyLocatorList;
    }
    st.haveTimestamp = haveTimestamp;
    st.timestamp = getTimestamp();
    return st;
}

bool MessageReceiver::extractHeader(CDRMessage_t* m, Header_t* H) {
    const size_t len = std::min<size_t>(m->buffer.size(), m->max_size);
    if (!readRtpsHeader(destVersion.major, m->buffer.data(), len, H, &lastErr)) return false;
    m->w_pos = RTPSMESSAGE_HEADER_SIZE;
    return true;
}

// readData: n octets from pos, in order; no bound check and no advance.
bool MessageReceiver::readData(CDRMessage_t* m, octet* o, uint32_t length) {
    for (uint32_t i = 0; i < length; ++i) o[i] = byteAt(m, static_cast<uint64_t>(m->w_pos) + i);
    return true;
}

// readDataReversed: the octets readData would copy, last first.
bool MessageReceiver::readDataReversed(CDRMessage_t* m, octet* o, uint32_t length) {
    for (uint32_t i = 0; i < length; ++i) o[length - 1 - i] = byteAt(m, static_cast<uint64_t>(m->w_pos) + i);
    return true;
}

// readInt32: copied in order when the message byte order is the host's (DEFAULT_ENDIAN), reversed
// otherwise, so the value is the octets decoded in the message's byte order on any host.
bool MessageReceiver::readInt32(CDRMessage_t* m, int32_t* lo) {
    if (!canRead(m, 4)) return false;
    octet raw[4];
    if (m->msg_endian == DEFAULT_ENDIAN) readData(m, raw, 4); else readDataReversed(m, raw, 4);
    std::memcpy(lo, raw, 4);
    m->w_pos += 4;
    return true;
}

// readUInt32: the same bytes as readInt32; the value is the 32-bit pattern.
bool MessageReceiver::readUInt32(CDRMessage_t* m, uint32_t* ulo) {
    int32_t v;
    if (!readInt32(m, &v)) return false;
    std::memcpy(ulo, &v, 4);
    return true;
}

// readInt16: two octets, in order on a matching host and swapped otherwise.
bool MessageReceiver::readInt16(CDRMessage_t* m, int16_t* i16) {
    if (!canRead(m, 2)) return false;
    octet raw[2];
    if (m->msg_endian == DEFAULT_ENDIAN) readData(m, raw, 2); else readDataReversed(m, raw, 2);
    std::memcpy(i16, raw, 2);
    m->w_pos += 2;
    return true;
}

// readEntityId: four entity octets copied verbatim.
bool MessageReceiver::readEntityId(CDRMessage_t* m, EntityId_t* id) {
    if (!canRead(m, 4)) return false;
    readData(m, id->value.data(), 4);
    m->w_pos += 4;
    return true;
}

// readSequenceNumber: fails unless more than 8 octets lie before max_size; then high, then low.
bool MessageReceiver::readSequenceNumber(CDRMessage_t* m, SequenceNumber_t* sn) {
    if (!canRead(m, 8)) return false;
    return readInt32(m, &sn->high) && readUInt32(m, &sn->low);
}

// readOctet: the octet at pos.
bool MessageReceiver::readOctet(CDRMessage_t* m, octet* o) {
    if (!canRead(m, 1)) return false;
    *o = byteAt(m, m->w_pos);
    m->w_pos += 1;
    return true;
}

// readParameterList: read an id; the sentinel ends the list after skipping its 2-octet length.
// Any other id: read the length, copy that many value octets, append, skip the value.
// A failed bounded read aborts the list (false); parameters already read stay appended in order.
bool MessageReceiver::readParameterList(CDRMessage_t* m, std::vector<Parameter_t>* plist) {
    for (;;) {
        int16_t pid;
        if (!readInt16(m, &pid)) return false;
        if (static_cast<uint16_t>(pid) == PID_SENTINEL) {
            m->w_pos += 2;
            return true;
        }
        int16_t len16;
        if (!readInt16(m, &len16)) return false;
        const uint32_t len = static_cast<uint16_t>(len16);
        Parameter_t p;
        p.pid = static_cast<uint16_t>(pid);
        p.value.resize(len);
        readData(m, p.value.data(), len);
        plist->push_back(std::move(p));
        m->w_pos += len;
    }
}
}  // namespace rtps
}  // namespace moonds

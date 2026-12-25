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

void MessageReceiver::processMsg(const GuidPrefix_t& participantguidprefix, const octet* address,
                                 const octet* data, short length) {
    reset();
    destGuidPrefix = participantguidprefix;
    haveDestGuidPrefix = true;
    // Unicast reply locator 0 exists after reset; it takes the sender's 16-octet address.
    if (!unicastReplyLocatorList.empty() && address != nullptr)
        std::copy(address, address + 16, unicastReplyLocatorList[0].address.begin());
    // The buffer points at the data; the short length is stored into the uint16 max_size, so a
    // negative (wrapped) length becomes n mod 65536 >= 32768: that many received octets are kept.
    const uint16_t n = static_cast<uint16_t>(length);
    msg.buffer.assign(data, data == nullptr ? data : data + n);
    msg.max_size = n;
    msg.w_pos = 0;
}

bool MessageReceiver::extractHeader(CDRMessage_t* m, Header_t* H) {
    // Compares the absolute octets 0..3 with 'R','T','P','S' (82,84,80,83), whatever the read
    // position; false on mismatch. Otherwise true: no field is parsed, H and the state are untouched.
    (void)H;
    return byteAt(m, 0) == RTPS_MAGIC[0] && byteAt(m, 1) == RTPS_MAGIC[1] && byteAt(m, 2) == RTPS_MAGIC[2] &&
           byteAt(m, 3) == RTPS_MAGIC[3];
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

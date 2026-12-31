// moonds — CDRMessageCreator: primitives and RTPS fields in the message's byte order.
#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

// The creator holds no state: constructing one allocates and initialises nothing.
CDRMessageCreator::CDRMessageCreator() {}
// … and destroying one releases nothing.
CDRMessageCreator::~CDRMessageCreator() {}

namespace {
// Most significant byte first for BIGEND, least significant first for LITTLEEND.
template <typename U>
bool addUnsigned(CDRMessage_t* msg, U v) {
    constexpr uint32_t n = sizeof(U);
    octet b[n];
    for (uint32_t i = 0; i < n; ++i) {
        octet byte = static_cast<octet>((v >> (8 * (n - 1 - i))) & 0xFF);  // big-endian position i
        if (msg->msg_endian == BIGEND) b[i] = byte; else b[n - 1 - i] = byte;
    }
    return CDRMessageCreator::addData(msg, b, n);
}
}  // namespace

bool CDRMessageCreator::addOctet(CDRMessage_t* msg, octet o) { return addData(msg, &o, 1); }
bool CDRMessageCreator::addUshort(CDRMessage_t* msg, uint16_t us) { return addUnsigned<uint16_t>(msg, us); }
// Signed values are written in two's complement (-1 → FF FF FF FF).
bool CDRMessageCreator::addLong(CDRMessage_t* msg, int32_t l) { return addUnsigned<uint32_t>(msg, static_cast<uint32_t>(l)); }
bool CDRMessageCreator::addULong(CDRMessage_t* msg, uint32_t ul) { return addUnsigned<uint32_t>(msg, ul); }
bool CDRMessageCreator::addLongLong(CDRMessage_t* msg, int64_t ll) { return addUnsigned<uint64_t>(msg, static_cast<uint64_t>(ll)); }

bool CDRMessageCreator::addUInt16(CDRMessage_t* msg, uint16_t us) { return addUnsigned<uint16_t>(msg, us); }
bool CDRMessageCreator::addInt32(CDRMessage_t* msg, int32_t l) { return addUnsigned<uint32_t>(msg, static_cast<uint32_t>(l)); }
bool CDRMessageCreator::addUInt32(CDRMessage_t* msg, uint32_t ul) { return addUnsigned<uint32_t>(msg, ul); }
bool CDRMessageCreator::addInt64(CDRMessage_t* msg, int64_t ll) { return addUnsigned<uint64_t>(msg, static_cast<uint64_t>(ll)); }

namespace {
bool fits(const CDRMessage_t* msg, uint64_t n) { return msg->w_pos + n <= msg->max_size; }
}  // namespace

// EntityId: four raw octets in order, whatever the byte order.
bool CDRMessageCreator::addEntityId(CDRMessage_t* msg, const EntityId_t* id) {
    return addData(msg, id->value.data(), 4);
}

// SequenceNumber: high (signed 32-bit) then low (unsigned 32-bit), 8 bytes.
bool CDRMessageCreator::addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn) {
    if (!fits(msg, 8)) return false;
    return addLong(msg, sn->high) && addULong(msg, sn->low);
}

// SequenceNumberSet: base, numBits (32-bit), then 4 bytes per bitmap word.
bool CDRMessageCreator::addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns) {
    if (!fits(msg, 12 + 4ull * sns->bitmap.size())) return false;
    bool ok = addSequenceNumber(msg, &sns->base) && addULong(msg, sns->numBits);
    for (uint32_t w : sns->bitmap) ok = ok && addULong(msg, w);
    return ok;
}

// Parameter: pid (16), length (16), value.
bool CDRMessageCreator::addParameter(CDRMessage_t* msg, const Parameter_t* param) {
    if (!fits(msg, 4ull + param->value.size())) return false;
    return addUshort(msg, param->pid) && addUshort(msg, static_cast<uint16_t>(param->value.size())) &&
           addData(msg, param->value.data(), static_cast<uint32_t>(param->value.size()));
}

// createHeader: re-initialises msg with capacity RTPSMESSAGE_HEADER_SIZE (20) and writes, octet by
// octet, 'R','T','P','S', version major, minor, vendorId[0], vendorId[1] and the 12 prefix octets.
// msg->length = pos = 20; the buffer is then exactly full, so any later non-empty append is refused.
// No add* throws, so the result is always true.
bool CDRMessageCreator::createHeader(CDRMessage_t* msg, const Header_t* h) {
    initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE);
    const octet head[8] = {'R', 'T', 'P', 'S', h->version.major, h->version.minor, h->vendorId.v[0], h->vendorId.v[1]};
    for (octet o : head) addOctet(msg, o);
    for (octet o : h->guidPrefix.value) addOctet(msg, o);
    msg->length = msg->w_pos;
    return true;
}

// createSubmessageHeader: id, flags octet (flag i = bit i), 16-bit length in the message's byte order: 4 octets.
// Like createHeader it finishes with msg->length = pos (CdrMessageCreatorImpl: finish_length_eq_pos).
bool CDRMessageCreator::createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* sh, uint16_t length) {
    if (!fits(msg, 4)) return false;
    const bool ok = addOctet(msg, sh->submessageId) && addOctet(msg, sh->flagsOctet()) && addUshort(msg, length);
    msg->length = msg->w_pos;
    return ok;
}

}  // namespace rtps
}  // namespace moonds

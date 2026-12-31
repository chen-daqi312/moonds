// moonds — CDRMessage_t lifecycle and raw appends (CDRMessageCreator static methods),
// and CDRMessage cursor-based operations (clean-room; .einsteinOS/theory.md CdrMessageBuffer).
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/CDRMessage.hpp"

#include <algorithm>

namespace moonds {
namespace rtps {

// ─────────────────── CDRMessageCreator: buffer lifecycle and raw appends ────────────────────

// initCDRMsg(msg, size): an empty buffer of that byte size, keeping the byte order.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg, uint32_t size) {
    msg->buffer.clear();
    msg->buffer.reserve(size);
    msg->w_pos = 0;
    msg->max_size = storeU16(size);
    return true;
}

// initCDRMsg(msg): the same with RTPSMESSAGE_MAX_SIZE.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg) { return initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE); }

// addData: appends n bytes at w_pos iff they fit; bytes already written are untouched.
bool CDRMessageCreator::addData(CDRMessage_t* msg, const octet* data, uint32_t length) {
    if (static_cast<uint64_t>(msg->w_pos) + length > msg->max_size) return false;
    msg->buffer.insert(msg->buffer.end(), data, data + length);
    msg->w_pos += length;
    return true;
}

// addDataReversed: appends n bytes in reverse order.
bool CDRMessageCreator::addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length) {
    std::vector<octet> r(data, data + length);
    std::reverse(r.begin(), r.end());
    return addData(msg, r.data(), length);
}

// appendMsg(a, b): appends b's written bytes to a.
bool CDRMessageCreator::appendMsg(CDRMessage_t* first, const CDRMessage_t* second) {
    return addData(first, second->buffer.data(), second->w_pos);
}

// ──────────────────────────── CDRMessage cursor-based operations ─────────────────────────────
// initCDRMsg keeps msg_endian; addOctet and addUInt16 always return true;
// addEntityId uses the strict guard pos+4>=max_size; readers fail iff fewer bytes remain.

namespace {
// Encode value v into b[] in msg_endian byte order.
template <typename U>
void encode(Endianness_t e, U v, octet* b) {
    constexpr uint32_t n = sizeof(U);
    for (uint32_t i = 0; i < n; ++i) b[i] = static_cast<octet>((v >> (8 * (n - 1 - i))) & 0xFF);
    if (e == LITTLEEND) std::reverse(b, b + n);
}
// Decode n bytes from src[] in e byte order back to value U.
template <typename U>
U decode(Endianness_t e, const octet* src) {
    constexpr uint32_t n = sizeof(U);
    octet b[n];
    std::copy(src, src + n, b);
    if (e == LITTLEEND) std::reverse(b, b + n);
    U v = 0;
    for (uint32_t i = 0; i < n; ++i) v = static_cast<U>((v << 8) | b[i]);
    return v;
}
// Writers: CdrMessage.addData's guard — the written bytes plus n must fit the capacity
// (buffer.length + n <= cap), whatever the cursor; the cursor then advances by n.
bool room(const CDRMessage_t* msg, uint64_t n) {
    return static_cast<uint64_t>(msg->buffer.size()) + n <= msg->max_size;
}
// SequenceNumberSet bitmap words on the wire: ceil(numBits / 32).
uint32_t bitmapWords(uint32_t numBits) { return (numBits + 31u) / 32u; }
// Readers: enough bytes must remain in the buffer after the cursor (w_pos).
bool remains(const CDRMessage_t* msg, uint32_t n) {
    return static_cast<uint64_t>(msg->w_pos) + n <= msg->buffer.size();
}
}  // namespace

bool CDRMessage::initCDRMsg(CDRMessage_t* msg, uint32_t size) {
    msg->buffer.clear();
    msg->w_pos = 0;
    msg->length = 0;
    msg->max_size = storeU16(size);
    return true;  // msg_endian is not touched
}

// CDRMessage::initCDRMsg(msg): the protocol-defined default size (RTPS_MESSAGE_DEFAULT_SIZE).
bool CDRMessage::initCDRMsg(CDRMessage_t* msg) { return initCDRMsg(msg, RTPS_MESSAGE_DEFAULT_SIZE); }

// addData: succeeds iff written + n <= max_size; appends, advances the cursor by n; on failure unchanged.
bool CDRMessage::addData(CDRMessage_t* msg, const octet* data, uint32_t n) {
    if (!room(msg, n)) return false;
    msg->buffer.insert(msg->buffer.end(), data, data + n);
    msg->w_pos = static_cast<uint16_t>(msg->w_pos + n);
    return true;
}

// addDataReversed: appends n bytes in reverse order (same bound as addData).
bool CDRMessage::addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t n) {
    std::vector<octet> r(data, data + n);
    std::reverse(r.begin(), r.end());
    return addData(msg, r.data(), n);
}

// appendMsg(a, b): appends b's written bytes to a.
bool CDRMessage::appendMsg(CDRMessage_t* first, const CDRMessage_t* second) {
    return addData(first, second->buffer.data(), static_cast<uint32_t>(second->buffer.size()));
}

// addOctet: ignores addData's result; always reports true (overflow silently dropped).
bool CDRMessage::addOctet(CDRMessage_t* msg, octet o) {
    addData(msg, &o, 1);
    return true;
}

// addUInt16: native copy when msg_endian == DEFAULT_ENDIAN, else two swapped one-byte writes
// so a near-full buffer receives only the first byte. Always reports true.
bool CDRMessage::addUInt16(CDRMessage_t* msg, uint16_t n) {
    octet native[2];
    encode<uint16_t>(DEFAULT_ENDIAN, n, native);
    if (msg->msg_endian == DEFAULT_ENDIAN) {
        addData(msg, native, 2);
    } else {
        addData(msg, &native[1], 1);  // swapped: first byte of the encoded opposite-endian value
        addData(msg, &native[0], 1);
    }
    return true;
}

bool CDRMessage::addUInt32(CDRMessage_t* msg, uint32_t n) {
    octet b[4]; encode<uint32_t>(msg->msg_endian, n, b); return addData(msg, b, 4);
}

bool CDRMessage::addInt32(CDRMessage_t* msg, int32_t n) {
    return addUInt32(msg, static_cast<uint32_t>(n));
}

// addInt64: 8 bytes in msg_endian.
bool CDRMessage::addInt64(CDRMessage_t* msg, int64_t n) {
    octet b[8]; encode<uint64_t>(msg->msg_endian, static_cast<uint64_t>(n), b); return addData(msg, b, 8);
}

// addEntityId: strict guard pos+4>=max_size (one stricter than addData); verbatim, any endian.
bool CDRMessage::addEntityId(CDRMessage_t* msg, const EntityId_t* id) {
    if (msg->buffer.size() + 4 >= msg->max_size) return false;
    return addData(msg, id->value.data(), 4);
}

// addSequenceNumber: high (int32) then low (uint32): 8 bytes.
bool CDRMessage::addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn) {
    if (!room(msg, 8)) return false;
    return addInt32(msg, sn->high) && addUInt32(msg, sn->low);
}

// addSequenceNumberSet: 8-byte base, numBits (uint32), then exactly ceil(numBits / 32) bitmap words:
// 12 + ceil(numBits/32) * 4 bytes. Missing words are written as 0, words beyond numBits are not written.
bool CDRMessage::addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns) {
    const uint32_t words = bitmapWords(sns->numBits);
    if (!room(msg, 12 + 4ull * words)) return false;
    bool ok = addSequenceNumber(msg, &sns->base) && addUInt32(msg, sns->numBits);
    for (uint32_t i = 0; i < words; ++i) ok = ok && addUInt32(msg, i < sns->bitmap.size() ? sns->bitmap[i] : 0u);
    return ok;
}

uint32_t CDRMessage::sequenceNumberSetWireSize(const SequenceNumberSet_t* sns) {
    return 12 + 4 * bitmapWords(sns->numBits);
}

// addParameter: the TLV triple, all or nothing.
bool CDRMessage::addParameter(CDRMessage_t* msg, const Parameter_t* param) {
    if (!room(msg, 4ull + param->value.size())) return false;
    octet h[2];
    encode<uint16_t>(msg->msg_endian, param->pid, h); addData(msg, h, 2);
    encode<uint16_t>(msg->msg_endian, static_cast<uint16_t>(param->value.size()), h); addData(msg, h, 2);
    return addData(msg, param->value.data(), static_cast<uint32_t>(param->value.size()));
}

// Readers: fail iff fewer bytes than needed remain after w_pos; decode in msg_endian and advance.
bool CDRMessage::readOctet(CDRMessage_t* msg, octet* o) {
    if (!remains(msg, 1)) return false;
    *o = msg->buffer[msg->w_pos]; msg->w_pos = static_cast<uint16_t>(msg->w_pos + 1); return true;
}
bool CDRMessage::readUInt16(CDRMessage_t* msg, uint16_t* n) {
    if (!remains(msg, 2)) return false;
    *n = decode<uint16_t>(msg->msg_endian, &msg->buffer[msg->w_pos]);
    msg->w_pos = static_cast<uint16_t>(msg->w_pos + 2); return true;
}
bool CDRMessage::readUInt32(CDRMessage_t* msg, uint32_t* n) {
    if (!remains(msg, 4)) return false;
    *n = decode<uint32_t>(msg->msg_endian, &msg->buffer[msg->w_pos]);
    msg->w_pos = static_cast<uint16_t>(msg->w_pos + 4); return true;
}
bool CDRMessage::readInt32(CDRMessage_t* msg, int32_t* n) {
    uint32_t u = 0; if (!readUInt32(msg, &u)) return false;
    *n = static_cast<int32_t>(u); return true;
}
bool CDRMessage::readData(CDRMessage_t* msg, octet* out, uint32_t n) {
    if (!remains(msg, n)) return false;
    std::copy(msg->buffer.begin() + msg->w_pos, msg->buffer.begin() + msg->w_pos + n, out);
    msg->w_pos = static_cast<uint16_t>(msg->w_pos + n); return true;
}
bool CDRMessage::readDataReversed(CDRMessage_t* msg, octet* out, uint32_t n) {
    if (!readData(msg, out, n)) return false;
    std::reverse(out, out + n);
    return true;
}
// readInt64: the symmetric reader of addInt64 — 8 bytes in msg_endian, two's complement.
bool CDRMessage::readInt64(CDRMessage_t* msg, int64_t* n) {
    if (!remains(msg, 8)) return false;
    *n = static_cast<int64_t>(decode<uint64_t>(msg->msg_endian, &msg->buffer[msg->w_pos]));
    msg->w_pos = static_cast<uint16_t>(msg->w_pos + 8); return true;
}
// readSequenceNumberSet: the symmetric reader of addSequenceNumberSet (base, numBits, ceil(numBits/32) words).
// All or nothing: on failure the cursor is where it was.
bool CDRMessage::readSequenceNumberSet(CDRMessage_t* msg, SequenceNumberSet_t* sns) {
    const uint16_t at = msg->w_pos;
    SequenceNumberSet_t r;
    if (!readSequenceNumber(msg, &r.base) || !readUInt32(msg, &r.numBits) ||
        !remains(msg, 4ull * bitmapWords(r.numBits))) { msg->w_pos = at; return false; }
    r.bitmap.resize(bitmapWords(r.numBits));
    for (uint32_t& w : r.bitmap) readUInt32(msg, &w);
    *sns = r;
    return true;
}
// setPos: moves the cursor within the written bytes (Msg.wf: cursor <= buffer.length).
bool CDRMessage::setPos(CDRMessage_t* msg, uint32_t pos) {
    if (pos > msg->buffer.size()) return false;
    msg->w_pos = static_cast<uint16_t>(pos);
    return true;
}
// Msg.wf: cursor <= written bytes <= capacity.
bool CDRMessage::wellFormed(const CDRMessage_t* msg) {
    return msg->w_pos <= msg->buffer.size() && msg->buffer.size() <= msg->max_size;
}
bool CDRMessage::readSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn) {
    if (!remains(msg, 8)) return false;
    return readInt32(msg, &sn->high) && readUInt32(msg, &sn->low);
}
bool CDRMessage::readInt16(CDRMessage_t* msg, int16_t* n) {
    uint16_t u = 0; if (!readUInt16(msg, &u)) return false;
    *n = static_cast<int16_t>(u); return true;
}
bool CDRMessage::readEntityId(CDRMessage_t* msg, EntityId_t* id) {
    return readData(msg, id->value.data(), 4);
}
bool CDRMessage::readParameterList(CDRMessage_t* msg, std::vector<Parameter_t>* list, int16_t* size) {
    const uint16_t start = msg->w_pos;
    list->clear();
    for (;;) {
        const uint16_t at = msg->w_pos;
        uint16_t pid = 0, len = 0;
        if (!readUInt16(msg, &pid) || !readUInt16(msg, &len)) { msg->w_pos = at; return false; }
        if (pid == PID_SENTINEL) break;
        Parameter_t p; p.pid = pid; p.value.resize(len);
        if (!readData(msg, p.value.data(), len)) { msg->w_pos = at; return false; }
        list->push_back(p);
    }
    *size = static_cast<int16_t>(msg->w_pos - start);
    return true;
}

}  // namespace rtps
}  // namespace moonds

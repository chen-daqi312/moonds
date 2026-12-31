// moonds — CDRMessage: cursor-based byte operations on a CDRMessage_t buffer (clean-room;
// behaviour from .einsteinOS/theory.md, CdrMessageBuffer / include/eprosimartps/CDRMessage.h).
// Written for moonds; no reference source is copied.
#pragma once
#include <cstdint>

#include "moonds/rtps/CDRMessageCreator.hpp"

namespace moonds {
namespace rtps {

/// The protocol-defined default byte size of a CDRMessage initialised without a size
/// (CdrMessage: rtpsDefaultMsgSize = 10000). Fits the uint16 max_size field unchanged.
constexpr uint32_t RTPS_MESSAGE_DEFAULT_SIZE = 10000;
static_assert(storeU16(RTPS_MESSAGE_DEFAULT_SIZE) == RTPS_MESSAGE_DEFAULT_SIZE, "default size fits a uint16 field");

/// Static cursor-based operations on a CDRMessage_t.
///
/// Writers keep the invariant w_pos == buffer.size().
/// Readers treat w_pos as a read cursor and fail (returning false, cursor unchanged) iff
/// fewer bytes than needed remain in the buffer after the cursor; on success they decode
/// in msg_endian and advance the cursor.
class CDRMessage {
public:
    // § initialisation
    /// Empties the buffer; sets w_pos = length = 0 and max_size = size; msg_endian is kept.
    static bool initCDRMsg(CDRMessage_t* msg, uint32_t size);
    /// The same with RTPS_MESSAGE_DEFAULT_SIZE (10000): empty, pos 0, capacity 10000.
    static bool initCDRMsg(CDRMessage_t* msg);

    // § bounded appends
    /// Succeeds iff written bytes + n <= max_size (CdrMessage.addData: buffer.length + n <= cap);
    /// appends the bytes and advances the cursor by n. On failure the message is unchanged.
    static bool addData(CDRMessage_t* msg, const octet* data, uint32_t n);
    /// Appends the n bytes in reverse order (same bound as addData).
    static bool addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t n);
    /// appendMsg(a, b) is addData(a, b's written bytes).
    static bool appendMsg(CDRMessage_t* first, const CDRMessage_t* second);
    /// Ignores addData's result: always reports true (an overflowing octet is silently dropped).
    static bool addOctet(CDRMessage_t* msg, octet o);
    /// Native copy when msg_endian == DEFAULT_ENDIAN, otherwise two swapped one-byte writes,
    /// so a buffer with room for one byte receives only the first. Always reports true.
    static bool addUInt16(CDRMessage_t* msg, uint16_t n);
    /// Four bytes in msg_endian (little-endian is big-endian reversed).
    static bool addUInt32(CDRMessage_t* msg, uint32_t n);
    /// int32 as its two's-complement pattern, in msg_endian.
    static bool addInt32(CDRMessage_t* msg, int32_t n);
    /// int64 as its two's-complement pattern: 8 bytes in msg_endian (same bound as addData).
    static bool addInt64(CDRMessage_t* msg, int64_t n);
    /// Wire size of addSequenceNumberSet: 12 + ceil(numBits / 32) * 4.
    static uint32_t sequenceNumberSetWireSize(const SequenceNumberSet_t* sns);
    /// Strict guard: fails when written + 4 >= max_size (one stricter than addData).
    /// On success the four id octets are written verbatim, independent of byte order.
    static bool addEntityId(CDRMessage_t* msg, const EntityId_t* id);
    /// high (int32) then low (uint32): 8 bytes in msg_endian.
    static bool addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn);
    /// The 8-byte base, numBits (uint32), then exactly ceil(numBits / 32) bitmap words (missing ones as 0).
    static bool addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns);

    /// pid (uint16), value length (uint16), then the value octets: 4 + value.size() bytes in msg_endian.
    /// Fails, writing nothing, when they do not fit.
    static bool addParameter(CDRMessage_t* msg, const Parameter_t* param);

    // § cursor-based readers (fail iff fewer bytes than needed remain after w_pos)
    static bool readOctet(CDRMessage_t* msg, octet* o);
    static bool readUInt16(CDRMessage_t* msg, uint16_t* n);
    static bool readUInt32(CDRMessage_t* msg, uint32_t* n);
    static bool readInt32(CDRMessage_t* msg, int32_t* n);
    static bool readData(CDRMessage_t* msg, octet* out, uint32_t n);
    static bool readDataReversed(CDRMessage_t* msg, octet* out, uint32_t n);
    static bool readSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn);
    /// A signed 16-bit value: the same two bytes readUInt16 consumes.
    static bool readInt16(CDRMessage_t* msg, int16_t* n);
    /// The four id octets verbatim, whatever the byte order.
    static bool readEntityId(CDRMessage_t* msg, EntityId_t* id);
    /// Reads pid/length/value triples until PID_SENTINEL (consumed) and sets *size to the octets
    /// read. Every parameter advances the cursor by at least 4. Fails (false) when the buffer
    /// ends inside a parameter; the cursor then stays where the failing parameter began.
    static bool readParameterList(CDRMessage_t* msg, std::vector<Parameter_t>* list, int16_t* size);

    /// int64 in msg_endian: the 8 bytes addInt64 writes.
    static bool readInt64(CDRMessage_t* msg, int64_t* n);
    /// base, numBits and ceil(numBits / 32) words: what addSequenceNumberSet writes. All or nothing.
    static bool readSequenceNumberSet(CDRMessage_t* msg, SequenceNumberSet_t* sns);

    // § cursor
    /// Moves the cursor to `pos` (to read back bytes written there); fails beyond the written bytes.
    static bool setPos(CDRMessage_t* msg, uint32_t pos);
    /// Msg.wf: w_pos <= written bytes <= max_size.
    static bool wellFormed(const CDRMessage_t* msg);
};

}  // namespace rtps
}  // namespace moonds

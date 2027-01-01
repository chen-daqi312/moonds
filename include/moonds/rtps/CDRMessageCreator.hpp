// moonds — CDR message buffer and creator (clean-room; behaviour from .einsteinOS/theory.md, CdrMessageBuffer).
// The RTPS types include precedes the include guard (CdrMessageCreatorInterface).
#include "moonds/rtps/rtps_messages.hpp"

#ifndef CDRMESSAGECREATOR_H_
#define CDRMESSAGECREATOR_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <type_traits>
#include <vector>

namespace moonds {
namespace rtps {

/// Default capacity of a CDRMessage_t (RtpsMessageTypes / CdrMessageBuffer: 2048).
constexpr uint32_t RTPSMESSAGE_MAX_SIZE = 2048;

/// A uint16 field store keeps the value modulo 65536 (RtpsMessageTypes: storeU16).
constexpr uint16_t storeU16(uint32_t n) { return static_cast<uint16_t>(n % 65536u); }
static_assert(storeU16(RTPSMESSAGE_MAX_SIZE) == RTPSMESSAGE_MAX_SIZE, "max size fits a uint16 field");

/// A growing byte buffer with a write position, a capacity and a byte order.
/// Each message owns its bytes: copying, changing or destroying one never touches another.
struct CDRMessage_t {
    std::vector<octet> buffer;            // the bytes written so far (buffer.size() == w_pos)
    // pos and max_size are uint16 fields: values are stored modulo 65536.
    uint16_t w_pos = 0;                   // current write position
    uint16_t max_size = storeU16(RTPSMESSAGE_MAX_SIZE);
    // length is a uint16 field too; the reference leaves it uninitialised, moonds starts it at 0.
    uint16_t length = 0;
    Endianness_t msg_endian = BIGEND;

    CDRMessage_t() = default;
    explicit CDRMessage_t(uint32_t size) : max_size(storeU16(size)) { buffer.reserve(max_size); }
    /// The intended copy constructor (RtpsMessageTypes: copy_eq): pos, length, max_size, endianness
    /// and the buffer content are copied, and the copy has a buffer exactly when the source has one.
    CDRMessage_t(const CDRMessage_t& src)
        : w_pos(src.w_pos), max_size(src.max_size), length(src.length), msg_endian(src.msg_endian) {
        copyBufferFrom(src);
    }
    CDRMessage_t& operator=(const CDRMessage_t& src) {
        if (this != &src) {
            release();
            w_pos = src.w_pos; max_size = src.max_size; length = src.length; msg_endian = src.msg_endian;
            copyBufferFrom(src);
        }
        return *this;
    }
    CDRMessage_t(CDRMessage_t&&) = default;
    CDRMessage_t& operator=(CDRMessage_t&&) = default;
    ~CDRMessage_t() { release(); }

    /// Number of frees the destructor performs now: 1 with a buffer, 0 without.
    int dtorFrees() const { return hasBuffer() ? 1 : 0; }
    /// A fresh message has no buffer (no storage allocated).
    bool hasBuffer() const { return buffer.capacity() != 0; }
    /// The destructor's step: frees the buffer only when there is one; otherwise nothing happens.
    /// Afterwards no buffer remains, so a second release changes nothing (no double free).
    void release() {
        if (hasBuffer()) std::vector<octet>().swap(buffer);
    }

private:
    void copyBufferFrom(const CDRMessage_t& src) {
        if (!src.hasBuffer()) return;  // a NULL buffer copies as NULL
        buffer.reserve(src.buffer.capacity() > max_size ? src.buffer.capacity() : max_size);
        buffer.assign(src.buffer.begin(), src.buffer.end());
    }
};

/// Appends primitive values, RTPS fields and whole messages to a CDRMessage_t.
/// Every add* returns true exactly when the write fits in max_size; on false nothing is written.
class CDRMessageCreator {
public:
    /// The submessage implementations that complete the creator, in the order they follow it
    /// (CdrMessageCreatorImpl: trailingIncludes): Data first, Gap last. Each is src/rtps/<name>.cpp.
    static std::array<const char*, 4> submessageImplementations() {
        return {{"DataMsg", "HeartbeatMsg", "AckNackMsg", "GapMsg"}};
    }
    /// Holds no state of its own: every operation is static.
    CDRMessageCreator();
    /// Releases nothing: there is nothing owned.
    virtual ~CDRMessageCreator();
    // buffer lifecycle
    static bool initCDRMsg(CDRMessage_t* msg, uint32_t size);
    static bool initCDRMsg(CDRMessage_t* msg);
    static bool appendMsg(CDRMessage_t* first, const CDRMessage_t* second);

    // raw data
    static bool addData(CDRMessage_t* msg, const octet* data, uint32_t length);
    static bool addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length);

    // primitives, in the message's byte order
    static bool addOctet(CDRMessage_t* msg, octet o);
    static bool addUshort(CDRMessage_t* msg, uint16_t us);
    static bool addLong(CDRMessage_t* msg, int32_t l);       // CDR long: 4 bytes
    static bool addULong(CDRMessage_t* msg, uint32_t ul);    // CDR unsigned long: 4 bytes
    static bool addLongLong(CDRMessage_t* msg, int64_t ll);  // 8 bytes
    // CdrMessageWriter names: multi-octet integers in the message byte order (big and little
    // layouts are reverses of each other); same bytes as addUshort / addLong / addULong / addLongLong.
    static bool addUInt16(CDRMessage_t* msg, uint16_t us);
    static bool addInt32(CDRMessage_t* msg, int32_t l);
    static bool addUInt32(CDRMessage_t* msg, uint32_t ul);
    static bool addInt64(CDRMessage_t* msg, int64_t ll);

    // RTPS fields
    static bool addEntityId(CDRMessage_t* msg, const EntityId_t* id);
    static bool addSequenceNumber(CDRMessage_t* msg, const SequenceNumber_t* sn);
    static bool addSequenceNumberSet(CDRMessage_t* msg, const SequenceNumberSet_t* sns);
    static bool addParameter(CDRMessage_t* msg, const Parameter_t* param);

    // headers
    static bool createHeader(CDRMessage_t* msg, const Header_t* h);
    static bool createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* sh, uint16_t length);

    // ACKNACK
    static bool createSubmessageAcknack(CDRMessage_t* msg, SubmsgAcknack_t* SubM);
    static bool createMessageAcknack(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgAcknack_t* SubM);
    /// One pass of the acknack flag loop: bit 0 and BIGEND when endiannessFlag (LITTLEEND otherwise),
    /// bit 1 when finalFlag. Idempotent: one pass gives the same as eight.
    static void acknackFlagStep(SubmsgAcknack_t* SubM, Endianness_t* tmpEndian);
    /// AckNackSubmessage, sentences 1-2: readerId (4) ++ writerId (4) ++ readerSNState (base 8 ++ tail)
    /// ++ count (int32, 4) into `body`, a fresh BIGEND buffer, before any flag is examined.
    static bool serializeAcknackBody(CDRMessage_t* body, const SubmsgAcknack_t* SubM);
    /// AckNackSubmessage, sentences 3-4: the flags are reset to 0 (prior flags ignored), the flag loop
    /// runs 8 times; returns the declared msg_endian (BIGEND when endiannessFlag, else LITTLEEND).
    static Endianness_t computeAcknackFlags(SubmsgAcknack_t* SubM);

    // DATA
    static bool createSubmessageData(CDRMessage_t* msg, SubmsgData_t* SubM);
    static bool createMessageData(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgData_t* SubM);

    // HEARTBEAT
    static bool createSubmessageHeartbeat(CDRMessage_t* msg, SubmsgHeartbeat_t* SubM);
    static bool createMessageHeartbeat(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgHeartbeat_t* SubM);
    /// One pass of the heartbeat flag loop: bit 0 and BIGEND when endiannessFlag (LITTLEEND otherwise),
    /// bit 1 when finalFlag, bit 2 when livelinessFlag. Idempotent: one pass gives the same as eight.
    static void heartbeatFlagStep(SubmsgHeartbeat_t* SubM, Endianness_t* tmpEndian);
    /// HeartbeatSubmessage, sentences 1-2: readerId (4) ++ writerId (4) ++ firstSN (8) ++ lastSN (8) ++
    /// count (int32, 4), always 28 octets, into `body`, a fresh BIGEND buffer, before any flag is examined.
    static bool serializeHeartbeatBody(CDRMessage_t* body, const SubmsgHeartbeat_t* SubM);
    /// HeartbeatSubmessage, sentences 3-4: flags reset to 0, the flag loop runs 8 times (BIT(0..2) only);
    /// returns the declared msg_endian (BIGEND when endiannessFlag, else LITTLEEND).
    static Endianness_t computeHeartbeatFlags(SubmsgHeartbeat_t* SubM);

    // GAP
    static bool createSubmessageGap(CDRMessage_t* msg, SubmsgGap_t* SubM);
    static bool createMessageGap(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, SubmsgGap_t* SubM);
    /// One pass of the gap flag loop: bit 0 and BIGEND when endiannessFlag (LITTLEEND otherwise).
    /// No other flag bit exists. Idempotent: one pass gives the same as eight.
    static void gapFlagStep(SubmsgGap_t* SubM, Endianness_t* tmpEndian);
    /// GapSubmessage sentences 1-2: readerId ++ writerId ++ gapStart ++ gapList (24 + tail octets),
    /// written into a fresh BIGEND buffer before any flag is examined.
    static bool serializeGapBody(CDRMessage_t* body, const SubmsgGap_t* SubM);
    /// GapSubmessage sentences 3-4: flags reset, 8 passes OR-ing BIT(0) when endiannessFlag;
    /// returns the declared endianness (BIGEND when endiannessFlag, else LITTLEEND).
    static Endianness_t computeGapFlags(SubmsgGap_t* SubM);
};

// ───────────── CdrMessageCreatorImpl: the byte layouts the two header builders write ─────────────

/// encodeU16: big-endian high byte first, little-endian low byte first (two octets, both bytes).
constexpr std::array<octet, 2> encodeU16(Endianness_t e, uint16_t n) {
    return e == BIGEND ? std::array<octet, 2>{{static_cast<octet>(n >> 8), static_cast<octet>(n & 0xFF)}}
                       : std::array<octet, 2>{{static_cast<octet>(n & 0xFF), static_cast<octet>(n >> 8)}};
}
/// decodeU16: inverts encodeU16 for either byte order.
constexpr uint16_t decodeU16(Endianness_t e, octet b0, octet b1) {
    return e == BIGEND ? static_cast<uint16_t>(b0 * 256 + b1) : static_cast<uint16_t>(b1 * 256 + b0);
}
static_assert(decodeU16(BIGEND, std::get<0>(encodeU16(BIGEND, 0xABCD)), std::get<1>(encodeU16(BIGEND, 0xABCD))) == 0xABCD, "BE round trip");
static_assert(decodeU16(LITTLEEND, std::get<0>(encodeU16(LITTLEEND, 0xABCD)), std::get<1>(encodeU16(LITTLEEND, 0xABCD))) == 0xABCD, "LE round trip");

/// headerBytes: 'R','T','P','S', major, minor, vendor[0], vendor[1], then the 12 prefix octets (20).
inline std::array<octet, RTPSMESSAGE_HEADER_SIZE> headerBytes(const Header_t& h) {
    std::array<octet, RTPSMESSAGE_HEADER_SIZE> b{{'R', 'T', 'P', 'S', h.version.major, h.version.minor,
                                                  h.vendorId.v[0], h.vendorId.v[1]}};
    for (int i = 0; i < 12; ++i) b[8 + i] = h.guidPrefix.value[i];
    return b;
}
/// subHeaderBytes: id, flags, then the 16-bit length in byte order e (4).
inline std::array<octet, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE> subHeaderBytes(octet id, octet flags, uint16_t len, Endianness_t e) {
    const std::array<octet, 2> l = encodeU16(e, len);
    return {{id, flags, l[0], l[1]}};
}
/// Reads back what subHeaderBytes wrote: id, flags (bit i -> flags[i]) and the length.
inline bool parseSubmessageHeader(const octet* p, uint32_t n, Endianness_t e, SubmessageHeader_t* sh, uint16_t* len) {
    if (n < RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) return false;
    sh->submessageId = p[0];
    for (int i = 0; i < 8; ++i) sh->flags[i] = (p[1] & BIT(i)) != 0;
    *len = decodeU16(e, p[2], p[3]);
    sh->submessageLength = *len;
    return true;
}
/// finish: a builder ends with length = pos (the number of octets written).
inline void finishMessage(CDRMessage_t* msg) { msg->length = msg->w_pos; }

// ───────────── CdrMessageCreatorInterface: the declared builders, read from their signatures ─────────────

/// The four submessage kinds that have builders (CdrMessageCreatorInterface: SubmessageKind).
enum class BuilderKind : octet { data, heartbeat, acknack, gap };
constexpr BuilderKind kBuilderKinds[4] = {BuilderKind::data, BuilderKind::heartbeat, BuilderKind::acknack, BuilderKind::gap};

/// messageName / submessageName.
constexpr const char* messageBuilderName(BuilderKind k) {
    return k == BuilderKind::data ? "createMessageData"
         : k == BuilderKind::heartbeat ? "createMessageHeartbeat"
         : k == BuilderKind::acknack ? "createMessageAcknack" : "createMessageGap";
}
constexpr const char* submessageBuilderName(BuilderKind k) {
    return k == BuilderKind::data ? "createSubmessageData"
         : k == BuilderKind::heartbeat ? "createSubmessageHeartbeat"
         : k == BuilderKind::acknack ? "createSubmessageAcknack" : "createSubmessageGap";
}

/// Parameter count and return type of a static member, taken from its function type.
template <typename F> struct Signature;
template <typename R, typename... A> struct Signature<R (*)(A...)> {
    static constexpr int arity = static_cast<int>(sizeof...(A));
    static constexpr bool returnsBool = std::is_same<R, bool>::value;
};

/// One declared method: its name, parameter count and whether it returns bool.
struct DeclaredMethod {
    const char* name;
    int arity;
    bool returnsBool;
};
#define MOONDS_DECLARED(fn) DeclaredMethod{#fn, Signature<decltype(&CDRMessageCreator::fn)>::arity, \
                                           Signature<decltype(&CDRMessageCreator::fn)>::returnsBool}
/// CdrMessageCreatorInterface: methods — the ten builders, each arity read from the real signature.
constexpr DeclaredMethod kDeclaredMethods[10] = {
    MOONDS_DECLARED(createHeader),           MOONDS_DECLARED(createSubmessageHeader),
    MOONDS_DECLARED(createMessageData),      MOONDS_DECLARED(createSubmessageData),
    MOONDS_DECLARED(createMessageHeartbeat), MOONDS_DECLARED(createSubmessageHeartbeat),
    MOONDS_DECLARED(createMessageAcknack),   MOONDS_DECLARED(createSubmessageAcknack),
    MOONDS_DECLARED(createMessageGap),       MOONDS_DECLARED(createSubmessageGap)};
#undef MOONDS_DECLARED

constexpr bool sameName(const char* a, const char* b) {
    while (*a != '\0' && *a == *b) { ++a; ++b; }
    return *a == *b;
}
/// arity n: the declared parameter count of `name`, or -1 when no such method is declared.
constexpr int declaredArity(const char* name) {
    for (const DeclaredMethod& m : kDeclaredMethods)
        if (sameName(m.name, name)) return m.arity;
    return -1;
}
constexpr bool declaredNamesDistinct() {
    for (int i = 0; i < 10; ++i)
        for (int j = i + 1; j < 10; ++j)
            if (sameName(kDeclaredMethods[i].name, kDeclaredMethods[j].name)) return false;
    return true;
}
constexpr bool allDeclaredReturnBool() {
    for (const DeclaredMethod& m : kDeclaredMethods)
        if (!m.returnsBool) return false;
    return true;
}
constexpr bool everyKindHasBuilders() {
    for (BuilderKind k : kBuilderKinds)
        if (declaredArity(messageBuilderName(k)) != 3 || declaredArity(submessageBuilderName(k)) != 2 ||
            declaredArity(messageBuilderName(k)) != declaredArity(submessageBuilderName(k)) + 1)
            return false;
    return true;
}
static_assert(sizeof(kDeclaredMethods) / sizeof(kDeclaredMethods[0]) == 10, "ten builders are declared");
static_assert(declaredNamesDistinct(), "builder names are pairwise distinct");
static_assert(allDeclaredReturnBool(), "every builder returns bool");
static_assert(declaredArity("createHeader") == 2, "createHeader(msg, H)");
static_assert(declaredArity("createSubmessageHeader") == 3, "createSubmessageHeader(msg, SubMH, size)");
static_assert(everyKindHasBuilders(), "createMessageK(msg, guidprefix, SubM) and createSubmessageK(submsg, SubM)");
static_assert(std::has_virtual_destructor<CDRMessageCreator>::value, "the destructor is virtual");
static_assert(std::is_default_constructible<CDRMessageCreator>::value, "the class has a default constructor");

/// The builder kind of each submessage struct, and generic forwarding to its two builders:
/// buildMessage(msg, prefix, S) is buildSubmessage(submsg, S) plus the guid prefix.
template <typename S> struct BuilderOf;
template <> struct BuilderOf<SubmsgData_t> {
    static constexpr BuilderKind kind = BuilderKind::data;
    static bool sub(CDRMessage_t* m, SubmsgData_t* s) { return CDRMessageCreator::createSubmessageData(m, s); }
    static bool msg(CDRMessage_t* m, const GuidPrefix_t& g, SubmsgData_t* s) { return CDRMessageCreator::createMessageData(m, g, s); }
};
template <> struct BuilderOf<SubmsgHeartbeat_t> {
    static constexpr BuilderKind kind = BuilderKind::heartbeat;
    static bool sub(CDRMessage_t* m, SubmsgHeartbeat_t* s) { return CDRMessageCreator::createSubmessageHeartbeat(m, s); }
    static bool msg(CDRMessage_t* m, const GuidPrefix_t& g, SubmsgHeartbeat_t* s) { return CDRMessageCreator::createMessageHeartbeat(m, g, s); }
};
template <> struct BuilderOf<SubmsgAcknack_t> {
    static constexpr BuilderKind kind = BuilderKind::acknack;
    static bool sub(CDRMessage_t* m, SubmsgAcknack_t* s) { return CDRMessageCreator::createSubmessageAcknack(m, s); }
    static bool msg(CDRMessage_t* m, const GuidPrefix_t& g, SubmsgAcknack_t* s) { return CDRMessageCreator::createMessageAcknack(m, g, s); }
};
template <> struct BuilderOf<SubmsgGap_t> {
    static constexpr BuilderKind kind = BuilderKind::gap;
    static bool sub(CDRMessage_t* m, SubmsgGap_t* s) { return CDRMessageCreator::createSubmessageGap(m, s); }
    static bool msg(CDRMessage_t* m, const GuidPrefix_t& g, SubmsgGap_t* s) { return CDRMessageCreator::createMessageGap(m, g, s); }
};
template <typename S> bool buildSubmessage(CDRMessage_t* submsg, S* SubM) { return BuilderOf<S>::sub(submsg, SubM); }
template <typename S> bool buildMessage(CDRMessage_t* msg, const GuidPrefix_t& guidprefix, S* SubM) {
    return BuilderOf<S>::msg(msg, guidprefix, SubM);
}

}  // namespace rtps
}  // namespace moonds

// The class is reachable as eprosima::rtps::CDRMessageCreator (CdrMessageCreatorInterface: class_namespace).
namespace eprosima {
namespace rtps = ::moonds::rtps;
}  // namespace eprosima

#endif  // CDRMESSAGECREATOR_H_

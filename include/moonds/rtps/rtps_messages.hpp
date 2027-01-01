// moonds — RTPS message records (clean-room; behaviour from .einsteinOS/theory.md, RtpsMessageTypes).
#pragma once
#include <array>
#include <cstdint>
#include <vector>

namespace moonds {
namespace rtps {

using octet = uint8_t;

/// Byte order of a CDR message. In moonds, a set endianness flag means BIGEND.
enum Endianness_t : octet { LITTLEEND = 0, BIGEND = 1 };

/// The choice DEFAULT_ENDIAN makes (CdrMessageCreatorImpl: defaultEndian): LITTLEEND when
/// __LITTLE_ENDIAN__ is defined, else BIGEND when __BIG_ENDIAN__ is defined, else no value.
struct DefaultEndianChoice {
    bool defined;
    Endianness_t value;
};
constexpr DefaultEndianChoice defaultEndianFor(bool littleDefined, bool bigDefined) {
    return littleDefined ? DefaultEndianChoice{true, LITTLEEND}
                         : (bigDefined ? DefaultEndianChoice{true, BIGEND} : DefaultEndianChoice{false, LITTLEEND});
}

#if defined(__LITTLE_ENDIAN__)
#define MOONDS_LITTLE_ENDIAN_MACRO 1
#else
#define MOONDS_LITTLE_ENDIAN_MACRO 0
#endif
#if defined(__BIG_ENDIAN__)
#define MOONDS_BIG_ENDIAN_MACRO 1
#else
#define MOONDS_BIG_ENDIAN_MACRO 0
#endif

/// The host's byte order: a payload already in this order is copied as is.
/// __LITTLE_ENDIAN__ / __BIG_ENDIAN__ decide first. GCC on Linux defines neither, where the reference
/// leaves the constant undefined (and does not build); moonds then falls back to __BYTE_ORDER__.
#if MOONDS_LITTLE_ENDIAN_MACRO || MOONDS_BIG_ENDIAN_MACRO
constexpr Endianness_t DEFAULT_ENDIAN =
    defaultEndianFor(MOONDS_LITTLE_ENDIAN_MACRO != 0, MOONDS_BIG_ENDIAN_MACRO != 0).value;
#elif defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
constexpr Endianness_t DEFAULT_ENDIAN = BIGEND;
#else
constexpr Endianness_t DEFAULT_ENDIAN = LITTLEEND;
#endif

/// octetsToInlineQos of a DATA submessage: the bytes from after this field to the inline QoS
/// (readerId 4 + writerId 4 + writerSN 8).
constexpr uint16_t RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG = 16;
/// HEARTBEAT body: readerId(4) + writerId(4) + firstSN(8) + lastSN(8) + count(4).
constexpr uint16_t RTPSMESSAGE_HEARTBEAT_BODY_SIZE = 4 + 4 + 8 + 8 + 4;
static_assert(RTPSMESSAGE_HEARTBEAT_BODY_SIZE == 28, "HEARTBEAT body is 28 octets");
/// Parameter id that closes a parameter list.
constexpr uint16_t PID_SENTINEL = 0x0001;

struct ProtocolVersion_t { octet major = 2; octet minor = 1; };
struct VendorId_t { std::array<octet, 2> v{{0, 0}}; };

constexpr ProtocolVersion_t PROTOCOLVERSION{};  // major 2, minor 1 from the member defaults (valid C++11)
constexpr VendorId_t VENDORID_UNKNOWN{};

struct GuidPrefix_t { std::array<octet, 12> value{}; };
static_assert(sizeof(GuidPrefix_t) == 12, "a GUID prefix is 12 octets");
/// The unset prefix: twelve zero octets (what a GuidPrefix_t holds before anyone assigns it).
constexpr GuidPrefix_t GUIDPREFIX_UNKNOWN{};

/// Three key octets and a kind octet; written raw, in order, in either byte order.
struct EntityId_t {
    std::array<octet, 4> value{};
    EntityId_t() = default;
    EntityId_t(octet k0, octet k1, octet k2, octet kind) : value{{k0, k1, k2, kind}} {}
};

/// Signed high word then unsigned low word.
struct SequenceNumber_t {
    int32_t high = 0;
    uint32_t low = 0;
};

/// Bitmap base, number of bits, and 32-bit bitmap words.
struct SequenceNumberSet_t {
    SequenceNumber_t base;
    uint32_t numBits = 0;
    std::vector<uint32_t> bitmap;
};

/// Parameter id and value octets (length is the value's length).
struct Parameter_t {
    uint16_t pid = 0;
    std::vector<octet> value;
};

/// RTPS header: "RTPS", version, vendor, GUID prefix.
/// Header_t() defaults to PROTOCOLVERSION (2.1) and VENDORID_UNKNOWN ({0,0}); the prefix is 12 octets.
/// On the wire it is magic(4) + version(2) + vendor(2) + prefix(12) octets.
constexpr uint16_t RTPSMESSAGE_HEADER_SIZE = 4 + 2 + 2 + 12;
static_assert(RTPSMESSAGE_HEADER_SIZE == 20, "the RTPS header is 20 octets");
struct Header_t {
    ProtocolVersion_t version;
    VendorId_t vendorId;
    GuidPrefix_t guidPrefix;
    /// RtpsMessageTypes: Header.init sets the version and the unknown vendor only; the guid prefix
    /// is not initialised by the constructor and stays unset (GUIDPREFIX_UNKNOWN) until assigned.
    Header_t() : version(PROTOCOLVERSION), vendorId(VENDORID_UNKNOWN) {}
    /// header_init_guid_unset: false for a freshly constructed header, true once a prefix is assigned.
    bool hasGuidPrefix() const { return guidPrefix.value != GUIDPREFIX_UNKNOWN.value; }
};

/// A header value is fully determined by its fields (the destructor does nothing).
inline bool operator==(const ProtocolVersion_t& a, const ProtocolVersion_t& b) { return a.major == b.major && a.minor == b.minor; }
inline bool operator==(const VendorId_t& a, const VendorId_t& b) { return a.v == b.v; }
inline bool operator==(const GuidPrefix_t& a, const GuidPrefix_t& b) { return a.value == b.value; }
inline bool operator==(const Header_t& a, const Header_t& b) {
    return a.version == b.version && a.vendorId == b.vendorId && a.guidPrefix == b.guidPrefix;
}
inline bool operator!=(const Header_t& a, const Header_t& b) { return !(a == b); }

/// Submessage kinds — typed enumerators; the macros below name each one.
enum SubmessageKind : octet {
    SUBMSG_PAD          = 0x01,
    SUBMSG_ACKNACK      = 0x06,
    SUBMSG_HEARTBEAT    = 0x07,
    SUBMSG_GAP          = 0x08,
    SUBMSG_INFO_TS      = 0x09,
    SUBMSG_INFO_SRC     = 0x0c,
    SUBMSG_INFO_REPLY_IP4 = 0x0d,
    SUBMSG_INFO_DST     = 0x0e,
    SUBMSG_INFO_REPLY   = 0x0f,
    SUBMSG_NACK_FRAG    = 0x12,
    SUBMSG_HEARTBEAT_FRAG = 0x13,
    SUBMSG_DATA         = 0x15,
    SUBMSG_DATA_FRAG    = 0x16
};

/// Submessage id macros: each names its SubmessageKind enumerator (rtps_messages.h defines
/// the ids as macros; moonds keeps the typed enumerator behind each one).
#define PAD            SUBMSG_PAD            // 0x01
#define ACKNACK        SUBMSG_ACKNACK        // 0x06
#define HEARTBEAT      SUBMSG_HEARTBEAT      // 0x07
#define GAP            SUBMSG_GAP            // 0x08
#define INFO_TS        SUBMSG_INFO_TS        // 0x09
#define INFO_SRC       SUBMSG_INFO_SRC       // 0x0c
#define INFO_REPLY_IP4 SUBMSG_INFO_REPLY_IP4 // 0x0d
#define INFO_DST       SUBMSG_INFO_DST       // 0x0e
#define INFO_REPLY     SUBMSG_INFO_REPLY     // 0x0f
#define NACK_FRAG      SUBMSG_NACK_FRAG      // 0x12
#define HEARTBEAT_FRAG SUBMSG_HEARTBEAT_FRAG // 0x13
#define DATA           SUBMSG_DATA           // 0x15
#define DATA_FRAG      SUBMSG_DATA_FRAG      // 0x16

/// The thirteen kinds, in declaration order.
constexpr SubmessageKind kAllSubmessageKinds[13] = {
    SUBMSG_PAD, SUBMSG_ACKNACK, SUBMSG_HEARTBEAT, SUBMSG_GAP, SUBMSG_INFO_TS, SUBMSG_INFO_SRC,
    SUBMSG_INFO_REPLY_IP4, SUBMSG_INFO_DST, SUBMSG_INFO_REPLY, SUBMSG_NACK_FRAG,
    SUBMSG_HEARTBEAT_FRAG, SUBMSG_DATA, SUBMSG_DATA_FRAG};

/// Codes are pairwise distinct (the code determines the kind); every code fits one octet.
/// Written as single-return recursion so the header also compiles as C++11 (-std=c++0x).
constexpr bool submessageCodeUniqueFrom(int i, int j) {
    return j >= 13 ? true
                   : (kAllSubmessageKinds[i] != kAllSubmessageKinds[j] && submessageCodeUniqueFrom(i, j + 1));
}
constexpr bool submessageCodesDistinctFrom(int i) {
    return i >= 13 ? true : (submessageCodeUniqueFrom(i, i + 1) && submessageCodesDistinctFrom(i + 1));
}
constexpr bool submessageCodesDistinct() { return submessageCodesDistinctFrom(0); }
static_assert(submessageCodesDistinct(), "SubmessageKind codes are pairwise distinct");

/// RtpsMessageTypes: submessageIds — the name/id table, PAD 0x01 ... DATA_FRAG 0x16.
struct SubmessageIdEntry {
    const char* name;
    octet id;
};
constexpr SubmessageIdEntry kSubmessageIdTable[13] = {
    {"PAD", PAD},           {"ACKNACK", ACKNACK},       {"HEARTBEAT", HEARTBEAT},
    {"GAP", GAP},           {"INFO_TS", INFO_TS},       {"INFO_SRC", INFO_SRC},
    {"INFO_REPLY_IP4", INFO_REPLY_IP4},                 {"INFO_DST", INFO_DST},
    {"INFO_REPLY", INFO_REPLY},                         {"NACK_FRAG", NACK_FRAG},
    {"HEARTBEAT_FRAG", HEARTBEAT_FRAG},                 {"DATA", DATA},
    {"DATA_FRAG", DATA_FRAG}};
constexpr bool cstrEqual(const char* a, const char* b) {
    while (*a != '\0' && *a == *b) { ++a; ++b; }
    return *a == *b;
}
/// submessageIds.lookup: true and *id set when `name` is in the table; false (id untouched) otherwise.
constexpr bool submessageIdByName(const char* name, octet* id) {
    for (const SubmessageIdEntry& e : kSubmessageIdTable)
        if (cstrEqual(e.name, name)) { *id = e.id; return true; }
    return false;
}
constexpr octet submessageIdOf(const char* name) {
    octet id = 0;
    return submessageIdByName(name, &id) ? id : octet{0};
}
/// submessageNames_nodup: the thirteen names are pairwise distinct.
constexpr bool submessageNamesDistinct() {
    for (int i = 0; i < 13; ++i)
        for (int j = i + 1; j < 13; ++j)
            if (cstrEqual(kSubmessageIdTable[i].name, kSubmessageIdTable[j].name)) return false;
    return true;
}
static_assert(sizeof(kSubmessageIdTable) / sizeof(kSubmessageIdTable[0]) == 13, "thirteen submessage ids");
static_assert(submessageNamesDistinct(), "submessage names are pairwise distinct");
static_assert(submessageIdOf("DATA") == 0x15 && submessageIdOf("HEARTBEAT") == 0x07 &&
              submessageIdOf("ACKNACK") == 0x06 && submessageIdOf("GAP") == 0x08 &&
              submessageIdOf("INFO_TS") == 0x09, "data/heartbeat/acknack/gap/info_ts ids");
static_assert(sizeof(SubmessageKind) == 1, "a SubmessageKind is one octet on the wire");

/// Decodes a submessage id octet: true and *kind set for a listed code; false (kind untouched)
/// for any other octet, such as 0x00 or 0x02. Decoding inverts the encoding.
inline bool submessageKindFromCode(octet code, SubmessageKind* kind) {
    switch (code) {
        case SUBMSG_PAD: case SUBMSG_ACKNACK: case SUBMSG_HEARTBEAT: case SUBMSG_GAP:
        case SUBMSG_INFO_TS: case SUBMSG_INFO_SRC: case SUBMSG_INFO_REPLY_IP4:
        case SUBMSG_INFO_DST: case SUBMSG_INFO_REPLY: case SUBMSG_NACK_FRAG:
        case SUBMSG_HEARTBEAT_FRAG: case SUBMSG_DATA: case SUBMSG_DATA_FRAG:
            if (kind != nullptr) *kind = static_cast<SubmessageKind>(code);
            return true;
        default:
            return false;
    }
}

/// BIT(i): the i-th flag bit for i <= 7 (1, 2, 4, ..., 128) and 0 beyond, so any OR of them is an octet.
constexpr octet BIT(int i) { return (i >= 0 && i <= 7) ? static_cast<octet>(1u << i) : octet{0}; }
static_assert(BIT(0) == 1 && BIT(1) == 2 && BIT(2) == 4 && BIT(3) == 8 && BIT(7) == 128 && BIT(8) == 0, "BIT values");

/// The submessage header occupies id(1) + flags(1) + length(2) octets.
constexpr uint16_t RTPSMESSAGE_SUBMESSAGEHEADER_SIZE = 1 + 1 + 2;
static_assert(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4, "the submessage header is 4 octets");

/// The submessage header's fields: declared id, length, flags; written id, flags, length.
enum class SubmessageHeaderField : octet { submessageId, submessageLength, flags };
constexpr SubmessageHeaderField kSubmessageHeaderDeclOrder[3] = {
    SubmessageHeaderField::submessageId, SubmessageHeaderField::submessageLength, SubmessageHeaderField::flags};
constexpr SubmessageHeaderField kSubmessageHeaderWireOrder[3] = {
    SubmessageHeaderField::submessageId, SubmessageHeaderField::flags, SubmessageHeaderField::submessageLength};
/// Wire offset of each field (createSubmessageHeader writes in kSubmessageHeaderWireOrder).
constexpr int submessageHeaderWireOffset(SubmessageHeaderField f) {
    return f == SubmessageHeaderField::submessageId ? 0 : (f == SubmessageHeaderField::flags ? 1 : 2);
}
static_assert(kSubmessageHeaderDeclOrder[1] != kSubmessageHeaderWireOrder[1], "declaration and wire orders differ");

/// Submessage header: id (octet), 16-bit length, eight flags (flag i is BIT(i) of the flags octet).
struct SubmessageHeader_t {
    octet submessageId = PAD;
    uint16_t submessageLength = 0;
    bool flags[8] = {false, false, false, false, false, false, false, false};
    octet flagsOctet() const {
        octet o = 0;
        for (int i = 0; i < 8; ++i) if (flags[i]) o |= BIT(i);
        return o;
    }
};

/// The DATA flag octet (CdrMessageCreatorImpl: dataFlags): bit0 endianness, bit1 inline QoS,
/// bit2 data, bit3 key; bits 4..7 are always clear, so the octet is below 16.
constexpr octet dataFlagsOctet(bool endianness, bool inlineQos, bool data, bool key) {
    return static_cast<octet>((endianness ? 1 : 0) + 2 * (inlineQos ? 1 : 0) + 4 * (data ? 1 : 0) + 8 * (key ? 1 : 0));
}

struct SubmsgData_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true, inlineQosFlag = false, dataFlag = false, keyFlag = false;
    EntityId_t readerId, writerId;
    SequenceNumber_t writerSN;
    std::vector<Parameter_t> inlineQos;
    std::vector<octet> serializedPayload;
    SubmsgData_t() { SubmessageHeader.submessageId = SUBMSG_DATA; }
    /// RtpsMessageTypes: SubmsgData_t has 10 members (SubmessageHeader included).
    static constexpr int kNumFields = 10;
    /// DATA carries four flags, endianness first.
    static constexpr int kNumFlags = 4;
    std::array<bool, kNumFlags> flagList() const { return {{endiannessFlag, inlineQosFlag, dataFlag, keyFlag}}; }
    /// The flags octet from the bool fields: E = BIT(0), Q = BIT(1), D = BIT(2), K = BIT(3).
    octet headerFlags() const {
        return dataFlagsOctet(endiannessFlag, inlineQosFlag, dataFlag, keyFlag);
    }
};

struct SubmsgHeartbeat_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true, finalFlag = false, livelinessFlag = false;
    EntityId_t readerId, writerId;
    SequenceNumber_t firstSN, lastSN;
    int32_t count = 0;
    SubmsgHeartbeat_t() { SubmessageHeader.submessageId = SUBMSG_HEARTBEAT; }
    /// RtpsMessageTypes: SubmsgHeartbeat_t has 9 members (SubmessageHeader included).
    static constexpr int kNumFields = 9;
    /// HEARTBEAT carries three flags, endianness first.
    static constexpr int kNumFlags = 3;
    std::array<bool, kNumFlags> flagList() const { return {{endiannessFlag, finalFlag, livelinessFlag}}; }
    /// The flags octet from the bool fields: E = BIT(0), F = BIT(1), L = BIT(2).
    octet headerFlags() const {
        return static_cast<octet>((endiannessFlag ? BIT(0) : 0) | (finalFlag ? BIT(1) : 0) | (livelinessFlag ? BIT(2) : 0));
    }
};

struct SubmsgAcknack_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true, finalFlag = false;
    EntityId_t readerId, writerId;
    SequenceNumberSet_t readerSNState;
    int32_t count = 0;
    SubmsgAcknack_t() { SubmessageHeader.submessageId = SUBMSG_ACKNACK; }
    /// RtpsMessageTypes: SubmsgAcknack_t has 7 members (SubmessageHeader included).
    static constexpr int kNumFields = 7;
    /// ACKNACK carries two flags, endianness first.
    static constexpr int kNumFlags = 2;
    std::array<bool, kNumFlags> flagList() const { return {{endiannessFlag, finalFlag}}; }
    /// The flags octet from the bool fields: E = BIT(0), F = BIT(1).
    octet headerFlags() const { return static_cast<octet>((endiannessFlag ? BIT(0) : 0) | (finalFlag ? BIT(1) : 0)); }
};

struct SubmsgGap_t {
    SubmessageHeader_t SubmessageHeader;
    bool endiannessFlag = true;
    EntityId_t readerId, writerId;
    SequenceNumber_t gapStart;
    SequenceNumberSet_t gapList;
    SubmsgGap_t() { SubmessageHeader.submessageId = SUBMSG_GAP; }
    /// RtpsMessageTypes: SubmsgGap_t has 6 members (SubmessageHeader included).
    static constexpr int kNumFields = 6;
    /// GAP carries only the endianness flag.
    static constexpr int kNumFlags = 1;
    std::array<bool, kNumFlags> flagList() const { return {{endiannessFlag}}; }
    /// The flags octet from the bool field: only E = BIT(0).
    octet headerFlags() const { return endiannessFlag ? BIT(0) : octet{0}; }
};

/// RTPS time: signed seconds and an unsigned 2^-32 s fraction (8 octets on the wire).
struct Time_t {
    int32_t seconds = 0;
    uint32_t fraction = 0;
};

/// INFO_TS submessage: its header and a timestamp; it carries no boolean flag fields.
struct SubmsgInfoTS_t {
    SubmessageHeader_t SubmessageHeader;
    Time_t timestamp;
    SubmsgInfoTS_t() { SubmessageHeader.submessageId = SUBMSG_INFO_TS; }
    /// RtpsMessageTypes: SubmsgInfoTS_t has 2 members (SubmessageHeader included).
    static constexpr int kNumFields = 2;
    static constexpr int kNumFlags = 0;
};

}  // namespace rtps
}  // namespace moonds

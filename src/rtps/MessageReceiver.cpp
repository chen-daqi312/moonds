// moonds — RTPS message receiver state (clean-room; behaviour from .einsteinOS/theory.md,
// MessageReceiverState).
#include "moonds/rtps/MessageReceiver.hpp"

#include <algorithm>

namespace moonds {
namespace rtps {

MessageReceiver::MessageReceiver()
    : sourceVersion(PROTOCOLVERSION),
      sourceVendorId(VENDORID_UNKNOWN),
      sourceGuidPrefix(GUIDPREFIX_UNKNOWN),
      destGuidPrefix(GUIDPREFIX_UNKNOWN),  // storage zero-filled, but marked unset:
      haveDestGuidPrefix(false),           // the constructor does not bind a destination
      haveTimestamp(false),
      timestamp(TIME_INVALID) {
    unicastReplyLocatorList.clear();
    multicastReplyLocatorList.clear();
}

MessageReceiver::~MessageReceiver() {
    unicastReplyLocatorList.clear();
    multicastReplyLocatorList.clear();
}

void MessageReceiver::reset() {
    // The default reply locator: UDPv4, invalid address, invalid port, appended to both lists.
    // moonds clears the lists first, so they do not grow by one per received message.
    Locator_t defLoc;
    defLoc.kind = LOCATOR_KIND_UDPv4;
    defLoc.address = LOCATOR_ADDRESS_INVALID;
    defLoc.port = LOCATOR_PORT_INVALID;
    unicastReplyLocatorList.clear();
    multicastReplyLocatorList.clear();
    unicastReplyLocatorList.push_back(defLoc);
    multicastReplyLocatorList.push_back(defLoc);
}

void MessageReceiver::processMsg(const GuidPrefix_t& participantguidprefix, const octet* address,
                                 const octet* data, short length) {
    reset();
    destGuidPrefix = participantguidprefix;
    haveDestGuidPrefix = true;
    // Unicast reply locator 0 exists after reset; it takes the sender's 16-octet address.
    if (!unicastReplyLocatorList.empty() && address != nullptr)
        std::copy(address, address + 16, unicastReplyLocatorList[0].address.begin());
    // The message is the received bytes, max_size = length, w_pos = 0. A wrapped (negative) length
    // keeps no bytes.
    const uint32_t n = length > 0 ? static_cast<uint32_t>(length) : 0u;
    msg.buffer.assign(data, data == nullptr ? data : data + n);
    msg.max_size = storeU16(static_cast<uint32_t>(n));
    msg.w_pos = 0;
}

bool MessageReceiver::extractHeader(CDRMessage_t* m, Header_t* H) {
    // Anything shorter than four octets, or not starting with 'R','T','P','S' (82,84,80,83), is rejected.
    const std::vector<octet>& b = m->buffer;
    if (!rtpsMagicOk(b.data(), b.size())) return false;
    // Remainder: version (2), vendorId (2), GUID prefix (12) — a full 20-octet header is required,
    // and H is written only on success.
    if (b.size() < 20) return false;
    Header_t h;
    h.version.major = b[4];
    h.version.minor = b[5];
    h.vendorId.v = {{b[6], b[7]}};
    std::copy(b.begin() + 8, b.begin() + 20, h.guidPrefix.value.begin());
    *H = h;
    m->w_pos = 20;
    sourceVersion = h.version;
    sourceVendorId = h.vendorId;
    sourceGuidPrefix = h.guidPrefix;
    return true;
}

}  // namespace rtps
}  // namespace moonds

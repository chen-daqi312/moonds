#include "moonds/rtps/MessageReceiver.hpp"

namespace moonds {
namespace rtps {

// RTPS 8.3.4: before the first submessage the receiver state is
// sourceVersion = PROTOCOLVERSION, sourceVendorId = VENDORID_UNKNOWN,
// both GUID prefixes = UNKNOWN (all zero), one invalid locator in each
// reply list, haveTimestamp = false. The receive buffer is reserved once.
MessageReceiver::MessageReceiver(std::size_t buffer_size)
    : source_version_(kProtocolVersion),
      source_vendor_id_(kVendorIdUnknown),
      source_guid_prefix_{},
      dest_guid_prefix_{},
      unicast_reply_locators_{Locator{kLocatorKindInvalid, 0, {}}},
      multicast_reply_locators_{Locator{kLocatorKindInvalid, 0, {}}},
      have_timestamp_(false),
      timestamp_{0, 0} {
    buffer_.reserve(buffer_size);
}

// Releases the receive buffer and the reply locator lists.
MessageReceiver::~MessageReceiver() {
    buffer_.clear();
    buffer_.shrink_to_fit();
    unicast_reply_locators_.clear();
    multicast_reply_locators_.clear();
}

}  // namespace rtps
}  // namespace moonds

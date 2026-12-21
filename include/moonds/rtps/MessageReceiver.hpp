// moonds — RTPS message receiver.
// Mirrors include/eprosimartps/MessageReceiver.h from the eProsima reference
// (Fast-RTPS 1.5.x, commit 0983523d4ebe): class MessageReceiver (type).
// Holds the receiver state that RTPS (DDSI-RTPS 2.x, 8.3.4) defines for
// interpreting the submessages of one incoming message.
#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace moonds {
namespace rtps {

using GuidPrefix = std::array<std::uint8_t, 12>;
using VendorId = std::array<std::uint8_t, 2>;

struct ProtocolVersion {
    std::uint8_t major;
    std::uint8_t minor;
};

struct Locator {
    std::int32_t kind;
    std::uint32_t port;
    std::array<std::uint8_t, 16> address;
};

struct Time {
    std::int32_t seconds;
    std::uint32_t fraction;
};

class MessageReceiver {
public:
    static constexpr std::size_t kDefaultBufferSize = 65500;
    static constexpr ProtocolVersion kProtocolVersion{2, 1};
    static constexpr VendorId kVendorIdUnknown{{0, 0}};
    static constexpr std::int32_t kLocatorKindInvalid = -1;

    explicit MessageReceiver(std::size_t buffer_size = kDefaultBufferSize);
    ~MessageReceiver();

    MessageReceiver(const MessageReceiver&) = delete;
    MessageReceiver& operator=(const MessageReceiver&) = delete;

    const ProtocolVersion& sourceVersion() const { return source_version_; }
    const VendorId& sourceVendorId() const { return source_vendor_id_; }
    const GuidPrefix& sourceGuidPrefix() const { return source_guid_prefix_; }
    const GuidPrefix& destGuidPrefix() const { return dest_guid_prefix_; }
    const std::vector<Locator>& unicastReplyLocatorList() const { return unicast_reply_locators_; }
    const std::vector<Locator>& multicastReplyLocatorList() const { return multicast_reply_locators_; }
    bool haveTimestamp() const { return have_timestamp_; }
    const Time& timestamp() const { return timestamp_; }
    std::size_t bufferCapacity() const { return buffer_.capacity(); }

private:
    ProtocolVersion source_version_;
    VendorId source_vendor_id_;
    GuidPrefix source_guid_prefix_;
    GuidPrefix dest_guid_prefix_;
    std::vector<Locator> unicast_reply_locators_;
    std::vector<Locator> multicast_reply_locators_;
    bool have_timestamp_;
    Time timestamp_;
    std::vector<std::uint8_t> buffer_;
};

}  // namespace rtps
}  // namespace moonds

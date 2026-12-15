#pragma once
// moonds/Channel.hpp
//
// Generic DDS-backed typed channel — the C++ generalisation of AgentPipe.
//
// Channel<T> wraps a DDS topic so callers can send and receive arbitrary
// POD-compatible types without touching Fast-DDS directly.  The type T must
// be default-constructible and copyable.  For structured message exchange use
// AgentMessage directly; Channel<T> is for domain-specific message types.
//
// Quick start:
//   auto ch = moonds::Channel<int32_t>("sensor_frames", 0 /*domain*/);
//   ch.write(42);
//   int32_t v; ch.read(v, 500 /*ms*/);
//
// The channel uses RELIABLE/KEEP_LAST(1) QoS by default.

#include <chrono>
#include <functional>
#include <string>

namespace moonds {

/// Quality-of-service preset for a Channel.
struct ChannelQoS {
    bool   reliable   = true;   ///< false → BEST_EFFORT
    int    history    = 1;      ///< KEEP_LAST depth (0 = KEEP_ALL)
    bool   transient  = false;  ///< true → TRANSIENT_LOCAL durability
    int    deadline_ms = 0;     ///< 0 = no deadline
};

/// Internal detail — the type-erased DDS writer/reader pair.
namespace detail {
    class ChannelBase {
    public:
        virtual ~ChannelBase() = default;
    protected:
        ChannelBase(const std::string& topic, int domain, const ChannelQoS& qos,
                    std::size_t element_size);
        bool write_raw(const void* data, std::size_t size);
        bool read_raw(void* data, std::size_t size, int timeout_ms);
        const std::string& topic() const { return topic_; }
    private:
        std::string topic_;
    };
} // namespace detail

template <typename T>
class Channel : private detail::ChannelBase {
public:
    using value_type = T;
    using callback_t = std::function<void(const T&)>;

    explicit Channel(const std::string& topic,
                     int domain = 0,
                     const ChannelQoS& qos = {})
        : detail::ChannelBase(topic, domain, qos, sizeof(T)) {}

    /// Non-blocking write.  Returns true on success.
    bool write(const T& value)
    {
        return write_raw(&value, sizeof(T));
    }

    /// Blocking read with timeout.  Returns true if a value was received.
    bool read(T& out, int timeout_ms = 1000)
    {
        return read_raw(&out, sizeof(T), timeout_ms);
    }

    const std::string& topic() const { return detail::ChannelBase::topic(); }
};

} // namespace moonds

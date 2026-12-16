// uuid.NewString() and time.Now() as injectable sources.
#pragma once

#include <array>
#include <chrono>
#include <cstdint>
#include <mutex>
#include <random>
#include <string>

namespace moonds {
namespace adk {

// A generator of UUID strings. Implementations must never repeat a value and
// always return the canonical 36-character form.
class UuidSource {
 public:
  virtual ~UuidSource() = default;
  virtual std::string NewString() = 0;
};

// Formats 16 bytes as 8-4-4-4-12 lowercase hex (36 characters).
inline std::string FormatUuid(const std::array<std::uint8_t, 16>& b) {
  static const char* kHex = "0123456789abcdef";
  std::string s;
  s.reserve(36);
  for (std::size_t i = 0; i < 16; ++i) {
    if (i == 4 || i == 6 || i == 8 || i == 10) s.push_back('-');
    s.push_back(kHex[b[i] >> 4]);
    s.push_back(kHex[b[i] & 0x0f]);
  }
  return s;
}

// Random version-4 UUIDs, as uuid.NewString does. Thread-safe.
class RandomUuidSource final : public UuidSource {
 public:
  RandomUuidSource() {
    std::random_device rd;
    std::seed_seq seq{rd(), rd(), rd(), rd(), rd(), rd(), rd(), rd()};
    gen_.seed(seq);
  }
  std::string NewString() override {
    std::array<std::uint8_t, 16> b{};
    {
      std::lock_guard<std::mutex> lk(mu_);
      for (std::size_t i = 0; i < 16; i += 8) {
        std::uint64_t r = gen_();
        for (std::size_t j = 0; j < 8; ++j) b[i + j] = static_cast<std::uint8_t>(r >> (8 * j));
      }
    }
    b[6] = static_cast<std::uint8_t>((b[6] & 0x0f) | 0x40);
    b[8] = static_cast<std::uint8_t>((b[8] & 0x3f) | 0x80);
    return FormatUuid(b);
  }

 private:
  std::mutex mu_;
  std::mt19937_64 gen_;
};

// Deterministic, injective source: state n yields the UUID whose last 8 bytes
// encode n. Successive calls never repeat (UuidSource.inj).
class CounterUuidSource final : public UuidSource {
 public:
  explicit CounterUuidSource(std::uint64_t start = 0) : n_(start) {}
  std::string NewString() override {
    std::array<std::uint8_t, 16> b{};
    for (std::size_t j = 0; j < 8; ++j) b[15 - j] = static_cast<std::uint8_t>(n_ >> (8 * j));
    ++n_;
    return FormatUuid(b);
  }
  std::uint64_t state() const noexcept { return n_; }

 private:
  std::uint64_t n_;
};

inline UuidSource& DefaultUuidSource() {
  static RandomUuidSource src;
  return src;
}

using Time = std::chrono::system_clock::time_point;

// time.Now() as an injectable clock.
class Clock {
 public:
  virtual ~Clock() = default;
  virtual Time Now() = 0;
};

class SystemClock final : public Clock {
 public:
  Time Now() override { return std::chrono::system_clock::now(); }
};

inline Clock& DefaultClock() {
  static SystemClock c;
  return c;
}

}  // namespace adk
}  // namespace moonds

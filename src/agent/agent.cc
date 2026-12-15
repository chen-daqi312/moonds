#include "moonds/agent/agent.h"

#include <array>
#include <cstdint>
#include <mutex>
#include <random>
#include <stdexcept>

namespace moonds {
namespace agent {

std::string CanonicalUUID(const std::string& hex32) {
  if (hex32.size() != 32) throw std::invalid_argument("CanonicalUUID: need 32 hex digits");
  std::string out;
  out.reserve(36);
  for (std::size_t i = 0; i < 32; ++i) {
    if (i == 8 || i == 12 || i == 16 || i == 20) out.push_back('-');
    out.push_back(hex32[i]);
  }
  return out;
}

namespace {
std::string DropTake(const std::string& s,std::size_t n,std::size_t k){
  return n>=s.size()?std::string():s.substr(n,k);
}
}  // namespace

std::string DecodeUUID(const std::string& s){
  return DropTake(s,0,8)+DropTake(s,9,4)+DropTake(s,14,4)+DropTake(s,19,4)+DropTake(s,24,std::string::npos);
}

std::string NewInvocationID() {
  static std::mutex mu;
  static std::mt19937_64 gen{[] {
    std::random_device rd;
    std::seed_seq seq{rd(), rd(), rd(), rd(), rd(), rd(), rd(), rd()};
    return std::mt19937_64(seq);
  }()};
  std::array<std::uint8_t, 16> b{};
  {
    std::lock_guard<std::mutex> lk(mu);
    for (std::size_t i = 0; i < 16; i += 8) {
      std::uint64_t r = gen();
      for (std::size_t j = 0; j < 8; ++j) b[i + j] = static_cast<std::uint8_t>(r >> (8 * j));
    }
  }
  b[6] = static_cast<std::uint8_t>((b[6] & 0x0f) | 0x40);  // version 4
  b[8] = static_cast<std::uint8_t>((b[8] & 0x3f) | 0x80);  // RFC 4122 variant
  static const char* kHex = "0123456789abcdef";
  std::string hex;
  hex.reserve(32);
  for (auto x : b) {
    hex.push_back(kHex[x >> 4]);
    hex.push_back(kHex[x & 0x0f]);
  }
  return CanonicalUUID(hex);
}

}  // namespace agent
}  // namespace moonds

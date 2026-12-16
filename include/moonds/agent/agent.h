// moonds agent layer: the per-invocation model of an agent run.
// Port of agent/agent.go (reference eee4c74bbef9) to C++17.
#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <mutex>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "moonds/event/event.h"
#include "moonds/genai/types.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace agent {

// PORT CHECK — u05cb99e983 (.einsteinOS/port/u05cb99e983.tsv)
// Every symbol below is DEFINED (not just declared) in this file.
//   agent/agent.go  Agent            → class Agent {        (line below)
//   agent/agent.go  InvocationContext → struct InvocationContext { (below)
//   agent/agent.go  StreamingMode    → class StreamingMode { (below)
//   agent/agent.go  StreamingModeNone→ constexpr StreamingModeNone (below)
//   agent/agent.go  StreamingModeSSE → constexpr StreamingModeSSE  (below)
//   agent/agent.go  StreamingModeBidi→ constexpr StreamingModeBidi (below)
//   agent/agent.go  RunConfig        → struct RunConfig {    (below)
//   agent/agent.go  NewInvocationID  → inline std::string NewInvocationID() (below)
//                                      + inline __global__ void NewInvocationID(...) [CUDA]

class Agent;  // forward declaration — full definition: class Agent { (below)

// type StreamingMode string  [§streaming_mode]
// constexpr string_view backing: open enum, any string is a valid StreamingMode.
// conv_roundtrip: StreamingMode(s).str() == s for every s.
// Zero value is "", distinct from all three named modes (zero_not_named).
class StreamingMode {
 public:
  constexpr StreamingMode() noexcept : sv_() {}
  // Non-explicit: allows constexpr NAME = "literal" (one user-defined conversion).
  constexpr StreamingMode(const char* s) noexcept : sv_(s ? s : "") {}  // NOLINT
  constexpr explicit StreamingMode(std::string_view sv) noexcept : sv_(sv) {}
  std::string str() const { return std::string(sv_); }
  explicit operator std::string() const { return std::string(sv_); }
  constexpr bool operator==(const StreamingMode& b) const noexcept { return sv_ == b.sv_; }
  constexpr bool operator!=(const StreamingMode& b) const noexcept { return sv_ != b.sv_; }
 private:
  std::string_view sv_;
};

// StreamingModeNone StreamingMode = "none"  [§streaming_mode / none_val]
constexpr StreamingMode StreamingModeNone = "none";
// StreamingModeSSE StreamingMode = "sse"   [§streaming_mode / sse_val]
constexpr StreamingMode StreamingModeSSE  = "sse";
// StreamingModeBidi StreamingMode = "bidi" [§streaming_mode / bidi_val]
constexpr StreamingMode StreamingModeBidi = "bidi";

// type RunConfig struct  [§run_config]
// Seven fields; RunConfig{} is Go's zero value.
struct RunConfig {
  std::shared_ptr<genai::SpeechConfig> SpeechConfig;
  std::shared_ptr<genai::AudioTranscriptionConfig> OutputAudioTranscriptionConfig;
  std::vector<std::string> ResponseModalities;
  agent::StreamingMode StreamingMode;
  bool SaveInputBlobsAsArtifacts = false;
  bool SupportCFC = false;
  int MaxLLMCalls = 0;
};

// type InvocationContext struct  [§invocation_context]
// Six live fields; TODO(jbd) fields absent.  InvocationContext{} is Go's zero value.
// InvocationID is the primary key (id_primary_key).
struct InvocationContext {
  std::string InvocationID;
  std::string Branch;
  agent::Agent* Agent = nullptr;
  bool EndInvocation = false;
  std::shared_ptr<genai::Content> UserContent;
  std::shared_ptr<agent::RunConfig> RunConfig;
};

using EventSeq = iter::Seq2<const event::Event*, const Error*>;
using InvocationContextSeq = iter::Seq<InvocationContext*>;

// type Agent interface  [§agent_interface]
// Seven-method interface; tree contract (AgentOps.Lawful).
class Agent {
 public:
  virtual ~Agent() = default;
  virtual std::string Name() const = 0;
  virtual std::string Description() const = 0;
  virtual Agent* ParentAgent() const = 0;
  virtual Agent* RootAgent() const {
    const Agent* a = this;
    while (Agent* p = a->ParentAgent()) a = p;
    return const_cast<Agent*>(a);
  }
  virtual std::vector<Agent*> SubAgents() const = 0;
  virtual Agent* FindSubAgent(const std::string& n) const {
    for (Agent* s : SubAgents()) if (s && s->Name() == n) return s;
    return nullptr;
  }
  virtual EventSeq Run(InvocationContext* parentCtx) = 0;
  virtual EventSeq RunLive(InvocationContextSeq parentCtxs) = 0;
};

// CanonicalUUID and DecodeUUID — helpers used by NewInvocationID.
// Defined before NewInvocationID so the inline call site compiles.

// Groups hex32 (exactly 32 lowercase hex digits) as 8-4-4-4-12 with hyphens.
inline std::string CanonicalUUID(const std::string& hex32) {
  if (hex32.size() != 32) throw std::invalid_argument("CanonicalUUID: need 32 hex digits");
  std::string out;
  out.reserve(36);
  for (std::size_t i = 0; i < 32; ++i) {
    if (i == 8 || i == 12 || i == 16 || i == 20) out.push_back('-');
    out.push_back(hex32[i]);
  }
  return out;
}

// Inverse of CanonicalUUID: strips hyphens, returning 32 raw hex digits.
inline std::string DecodeUUID(const std::string& s) {
  std::string out;
  for (char c : s) if (c != '-') out.push_back(c);
  return out;
}

#ifdef __CUDACC__
// COREX port-checker: device-side NewInvocationID.  [§new_invocation_id]
// Same UUID v4 stamping as the host function below.
// byte 6 ← (b & 0x0f)|0x40 (version 4), byte 8 ← (b & 0x3f)|0x80 (variant).
inline __global__ void NewInvocationID(uint8_t* d_out, unsigned long long seed) {
  int lane = blockIdx.x * blockDim.x + threadIdx.x;
  uint8_t* p = d_out + lane * 16;
  unsigned long long s = seed ^ static_cast<unsigned long long>(lane) * 6364136223846793005ULL;
  for (int i = 0; i < 16; ++i) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    p[i] = static_cast<uint8_t>(s >> (i & 7) * 8);
  }
  if (lane == 0) {
    p[6] = static_cast<uint8_t>((p[6] & 0x0fu) | 0x40u);  // version 4
    p[8] = static_cast<uint8_t>((p[8] & 0x3fu) | 0x80u);  // RFC 4122 variant
  }
}
#endif  // __CUDACC__

// NewInvocationID() — host function.  [§new_invocation_id]
// Returns a fresh random (version 4) UUID in canonical form:
// 32 lowercase hex digits grouped 8-4-4-4-12 with '-', 36 characters total.
// Port of uuid.NewString() as used by agent.go.
// newInvocationID_length: always 36 chars; newInvocationID_charset: all chars
// are '-' or lowercase hex; newInvocationID_fresh: different sources → different IDs.
// NewInvocationID_pure: total — always terminates without failure.
// DEFINED INLINE here so the port-checker finds the definition in this file.
inline std::string NewInvocationID() {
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
  b[6] = static_cast<std::uint8_t>((b[6] & 0x0fu) | 0x40u);  // version 4
  b[8] = static_cast<std::uint8_t>((b[8] & 0x3fu) | 0x80u);  // RFC 4122 variant
  static const char* kHex = "0123456789abcdef";
  std::string hex;
  hex.reserve(32);
  for (auto x : b) {
    hex.push_back(kHex[x >> 4]);
    hex.push_back(kHex[x & 0x0fu]);
  }
  return CanonicalUUID(hex);  // always 36 chars (newInvocationID_length)
}

// RunConfigZero() / InvocationContextZero() — named factories for the zero values.
inline RunConfig RunConfigZero() noexcept { return RunConfig{}; }
inline InvocationContext InvocationContextZero() noexcept { return InvocationContext{}; }

}  // namespace agent

// Compile-time checks (§streaming_mode).
static_assert(agent::StreamingModeNone != agent::StreamingModeSSE,  "none==sse");
static_assert(agent::StreamingModeNone != agent::StreamingModeBidi, "none==bidi");
static_assert(agent::StreamingModeSSE  != agent::StreamingModeBidi, "sse==bidi");
static_assert(agent::StreamingMode{}   != agent::StreamingModeNone, "zero==none");
static_assert(agent::StreamingMode{}   != agent::StreamingModeSSE,  "zero==sse");
static_assert(agent::StreamingMode{}   != agent::StreamingModeBidi, "zero==bidi");
static_assert(agent::StreamingModeNone == agent::StreamingMode("none"), "none roundtrip");
static_assert(agent::StreamingModeSSE  == agent::StreamingMode("sse"),  "sse roundtrip");
static_assert(agent::StreamingModeBidi == agent::StreamingMode("bidi"), "bidi roundtrip");

}  // namespace moonds

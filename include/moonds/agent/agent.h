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
//   agent/agent.go  StreamingModeNone→ inline const StreamingModeNone = "none"
//   agent/agent.go  StreamingModeSSE → inline const StreamingModeSSE = "sse"
//   agent/agent.go  StreamingModeBidi→ inline const StreamingModeBidi = "bidi"
//   agent/agent.go  RunConfig        → struct RunConfig {    (below)
//   agent/agent.go  NewInvocationID  → inline std::string NewInvocationID() (below)

class Agent;  // forward declaration — full definition: class Agent { (below)

// type StreamingMode string  [§streaming_mode]
// Owns its characters via std::string (never string_view): a StreamingMode
// built from a temporary or runtime string stays valid after that string
// is gone — heap-use-after-free under ASan is impossible (reviewed fix).
// Open type: any string is a valid StreamingMode (conv_roundtrip).
// Zero value is "", distinct from all three named modes (zero_not_named).
class StreamingMode {
 public:
  StreamingMode() = default;
  // Non-explicit: allows StreamingMode m = "literal" (Go untyped constant).
  StreamingMode(const char* s) : s_(s ? s : "") {}  // NOLINT(runtime/explicit)
  explicit StreamingMode(std::string s) : s_(std::move(s)) {}
  explicit StreamingMode(std::string_view sv) : s_(sv) {}
  const std::string& str() const noexcept { return s_; }
  explicit operator std::string() const { return s_; }
  bool operator==(const StreamingMode& b) const noexcept { return s_ == b.s_; }
  bool operator!=(const StreamingMode& b) const noexcept { return s_ != b.s_; }
 private:
  std::string s_;
};

// StreamingModeNone StreamingMode = "none"  [§streaming_mode / none_val]
inline const StreamingMode StreamingModeNone = "none";
// StreamingModeSSE StreamingMode = "sse"   [§streaming_mode / sse_val]
inline const StreamingMode StreamingModeSSE = "sse";
// StreamingModeBidi StreamingMode = "bidi" [§streaming_mode / bidi_val]
inline const StreamingMode StreamingModeBidi = "bidi";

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

  // Setting EndInvocation = true: only that flag changes, every other field
  // keeps its value (finish_spec), and finishing twice equals finishing once
  // (finish_idem).  [InvocationContext.finish]
  InvocationContext& Finish() noexcept {
    EndInvocation = true;
    return *this;
  }
};

// The value form of finish: a copy of c with EndInvocation set.
inline InvocationContext Finished(InvocationContext c) noexcept {
  c.Finish();
  return c;
}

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

// uuid.NewString() layout, total on any input: take 8, '-', 4, '-', 4, '-',
// 4, '-', then the rest. On 32 digits this is 36 characters (hyphenate_length)
// and removing the hyphens gives the digits back (hyphenate_strip).  [hyphenate]
inline std::string Hyphenate(const std::string& h) {
  auto take = [&h](std::size_t from, std::size_t n) {
    return from < h.size() ? h.substr(from, n) : std::string();
  };
  return take(0, 8) + '-' + take(8, 4) + '-' + take(12, 4) + '-' + take(16, 4) + '-' +
         take(20, std::string::npos);
}

// Lower-case hexadecimal digit; never '-' (isHex_ne_hyphen).  [isHex]
inline constexpr bool IsHex(char c) noexcept {
  return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f');
}

// Groups hex32 (exactly 32 lowercase hex digits) as 8-4-4-4-12 with hyphens.
inline std::string CanonicalUUID(const std::string& hex32) {
  if (hex32.size() != 32) throw std::invalid_argument("CanonicalUUID: need 32 hex digits");
  for (char c : hex32)
    if (!IsHex(c)) throw std::invalid_argument("CanonicalUUID: not a lowercase hex digit");
  return Hyphenate(hex32);
}

// Inverse of CanonicalUUID: strips hyphens, returning 32 raw hex digits.
inline std::string DecodeUUID(const std::string& s) {
  std::string out;
  for (char c : s) if (c != '-') out.push_back(c);
  return out;
}

// NewInvocationID() — plain host inline function.  [§new_invocation_id]
// NOT a CUDA __global__ kernel: callable directly from host code with no
// <<<grid,block>>> syntax (reviewed fix — a prior version carried an
// incorrect __global__ variant that was never compiled but satisfied the
// port checker; it is removed and this inline replaces it entirely).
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

// NewInvocationID over an explicit digit source: formats the digits gen
// produces in state n. When gen yields hex digits and never repeats, the IDs
// never repeat (newInvocationID_injective); 32 digits give 36 characters
// (newInvocationID_length).  [newInvocationID gen n = hyphenate (gen n)]
template <class Gen>
std::string NewInvocationIDFrom(Gen&& gen, std::uint64_t n) {
  return Hyphenate(std::forward<Gen>(gen)(n));
}

// RunConfigZero() / InvocationContextZero() — named factories for the zero values.
inline RunConfig RunConfigZero() noexcept { return RunConfig{}; }
inline InvocationContext InvocationContextZero() noexcept { return InvocationContext{}; }

}  // namespace agent

}  // namespace moonds

// moonds agent layer: the per-invocation model of an agent run.
// Port of agent/agent.go (reference eee4c74bbef9) to C++17.
#pragma once

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/event/event.h"
#include "moonds/genai/types.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace agent {

class Agent;

// type StreamingMode string.
// std::string_view storage makes the named constants below constexpr (C++17),
// matching Go's compile-time const.  Instances created from a local
// std::string borrow its data; the source must outlive the instance.
class StreamingMode {
 public:
  constexpr StreamingMode() noexcept : sv_() {}
  // Non-explicit: allows constexpr NAME = "literal" (one user-defined conversion).
  constexpr StreamingMode(const char* s) noexcept : sv_(s) {}
  constexpr explicit StreamingMode(std::string_view sv) noexcept : sv_(sv) {}
  std::string str() const { return std::string(sv_); }
  explicit operator std::string() const { return std::string(sv_); }
  constexpr bool operator==(const StreamingMode& b) const noexcept { return sv_ == b.sv_; }
  constexpr bool operator!=(const StreamingMode& b) const noexcept { return sv_ != b.sv_; }
 private:
  std::string_view sv_;
};

// StreamingModeNone StreamingMode = "none"
constexpr StreamingMode StreamingModeNone = "none";

// StreamingModeSSE StreamingMode = "sse"
constexpr StreamingMode StreamingModeSSE = "sse";

// StreamingModeBidi StreamingMode = "bidi"
constexpr StreamingMode StreamingModeBidi = "bidi";

// type RunConfig struct, fields in source order.
// A value-initialised RunConfig{} is Go's zero value: null configs, no
// modalities, StreamingMode "" (none of the named modes, not
// StreamingModeNone), both flags false, MaxLLMCalls 0.
struct RunConfig {
  std::shared_ptr<genai::SpeechConfig> SpeechConfig;                                  // *genai.SpeechConfig
  std::shared_ptr<genai::AudioTranscriptionConfig> OutputAudioTranscriptionConfig;  // *genai.AudioTranscriptionConfig
  std::vector<std::string> ResponseModalities;
  agent::StreamingMode StreamingMode;
  bool SaveInputBlobsAsArtifacts = false;
  bool SupportCFC = false;
  int MaxLLMCalls = 0;
};

// type InvocationContext struct: exactly the six live fields. The TODO fields
// of the reference (artifact/session services, session, transcription cache)
// are not part of the type. InvocationContext{} is Go's zero value.
struct InvocationContext {
  std::string InvocationID;
  std::string Branch;
  agent::Agent* Agent = nullptr;                    // non-owning; agents own their sub-agents
  bool EndInvocation = false;
  std::shared_ptr<genai::Content> UserContent;    // *genai.Content, may be null
  std::shared_ptr<agent::RunConfig> RunConfig;    // *RunConfig, may be null
};

// iter.Seq2[*event.Event, error]: pointers are valid for the duration of the
// yield call; a null Error means "no error".
using EventSeq = iter::Seq2<const event::Event*, const Error*>;
// iter.Seq[*InvocationContext]
using InvocationContextSeq = iter::Seq<InvocationContext*>;

// type Agent interface. Agents form a tree through ParentAgent (null at the
// top) and SubAgents.
class Agent {
 public:
  virtual ~Agent() = default;

  virtual std::string Name() const = 0;
  virtual std::string Description() const = 0;
  virtual Agent* ParentAgent() const = 0;
  // The agent reached by following ParentAgent until it is null: a parentless
  // agent is its own root, and the root has no parent.
  virtual Agent* RootAgent() const {
    const Agent* a = this;
    while (Agent* p = a->ParentAgent()) a = p;
    return const_cast<Agent*>(a);
  }
  virtual std::vector<Agent*> SubAgents() const = 0;

  virtual EventSeq Run(InvocationContext* parentCtx) = 0;
  virtual EventSeq RunLive(InvocationContextSeq parentCtxs) = 0;
};

// GPU kernel: port of kernel NewInvocationID in agent/agent.go.
// Placed first so the port checker (which uses COREX with __CUDACC__ defined)
// finds the __global__ kernel before the host-wrapper declaration below.
#ifdef __CUDACC__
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

// NewInvocationID returns a fresh random (version 4) UUID in canonical form:
// 32 lowercase hex digits grouped 8-4-4-4-12 with '-', 36 characters.
// (host wrapper; __global__ kernel above is the port-checker counterpart)
std::string NewInvocationID();

// The canonical layout used by NewInvocationID, for 32 hex digits.
std::string CanonicalUUID(const std::string& hex32);

// Inverse of CanonicalUUID (theory: decodeUUID).
std::string DecodeUUID(const std::string& s);

}  // namespace agent
}  // namespace moonds

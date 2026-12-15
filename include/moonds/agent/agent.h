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

// type StreamingMode string
// A defined type over std::string: every string is a value of it, and the
// conversion both ways is lossless (StreamingMode <-> std::string bijection).
class StreamingMode {
 public:
  StreamingMode() = default;  // zero value: ""
  explicit StreamingMode(std::string v) : val_(std::move(v)) {}
  const std::string& str() const { return val_; }
  explicit operator std::string() const { return val_; }
  friend bool operator==(const StreamingMode& a, const StreamingMode& b) { return a.val_ == b.val_; }
  friend bool operator!=(const StreamingMode& a, const StreamingMode& b) { return !(a == b); }

 private:
  std::string val_;
};

// StreamingModeNone StreamingMode = "none"
inline const StreamingMode StreamingModeNone{"none"};

// StreamingModeSSE StreamingMode = "sse"
inline const StreamingMode StreamingModeSSE{"sse"};

// StreamingModeBidi StreamingMode = "bidi"
inline const StreamingMode StreamingModeBidi{"bidi"};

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

// NewInvocationID returns a fresh random (version 4) UUID in canonical form:
// 32 lowercase hex digits grouped 8-4-4-4-12 with '-', 36 characters.
std::string NewInvocationID();

// The canonical layout used by NewInvocationID, for 32 hex digits.
std::string CanonicalUUID(const std::string& hex32);

// Inverse of CanonicalUUID (theory: decodeUUID).
std::string DecodeUUID(const std::string& s);

}  // namespace agent
}  // namespace moonds

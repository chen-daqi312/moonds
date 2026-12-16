// Port of agent.go: the agent contract.
#pragma once

#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/adk/event.h"
#include "moonds/adk/uuid.h"
#include "moonds/genai/types.h"

namespace moonds {
namespace adk {

struct InvocationContext;
class Session;
class SessionService;

// type Agent interface { Name; Description; Run }.
// Run runs the agent with the caller context and the parent invocation
// context and yields either an event stream or an error.
class Agent {
 public:
  virtual ~Agent() = default;
  virtual std::string Name() const = 0;
  virtual std::string Description() const = 0;
  virtual Result<EventStream> Run(Context& ctx, InvocationContext* parentCtx) = 0;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type StreamingMode string. Owns its characters (std::string, never a view),
// so a mode built from a runtime or temporary string stays valid. Any string
// is representable; the zero value "" names none of the constants.
class StreamingMode {
 public:
  StreamingMode() = default;
  StreamingMode(const char* s) : s_(s ? s : "") {}  // NOLINT: Go untyped constant
  explicit StreamingMode(std::string s) : s_(std::move(s)) {}
  const std::string& str() const noexcept { return s_; }
  bool operator==(const StreamingMode& o) const noexcept { return s_ == o.s_; }
  bool operator!=(const StreamingMode& o) const noexcept { return s_ != o.s_; }

 private:
  std::string s_;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

inline const StreamingMode StreamingModeNone = "none";
inline const StreamingMode StreamingModeSSE = "sse";
inline const StreamingMode StreamingModeBidi = "bidi";

// The three declared constants, for exhaustive switches.
enum class StreamingModeKind { kNone, kSse, kBidi };

inline StreamingMode ToGo(StreamingModeKind k) {
  switch (k) {
    case StreamingModeKind::kNone: return StreamingModeNone;
    case StreamingModeKind::kSse: return StreamingModeSSE;
    case StreamingModeKind::kBidi: return StreamingModeBidi;
  }
  return StreamingMode();
}

// Parses a Go StreamingMode back to its constant; nullopt for any other
// string, including the zero value "".
inline std::optional<StreamingModeKind> ParseStreamingMode(const StreamingMode& m) {
  if (m == StreamingModeNone) return StreamingModeKind::kNone;
  if (m == StreamingModeSSE) return StreamingModeKind::kSse;
  if (m == StreamingModeBidi) return StreamingModeKind::kBidi;
  return std::nullopt;
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type AgentRunConfig struct: runtime related configuration. The zero
// configuration has no speech/transcription config, no modalities, an empty
// streaming mode, blob saving and CFC off, MaxLLMCalls = 0.
struct AgentRunConfig {
  std::shared_ptr<genai::SpeechConfig> SpeechConfig;
  std::shared_ptr<genai::AudioTranscriptionConfig> OutputAudioTranscriptionConfig;
  std::vector<std::string> ResponseModalities;
  adk::StreamingMode StreamingMode;
  bool SaveInputBlobsAsArtifacts = false;
  bool SupportCFC = false;
  int MaxLLMCalls = 0;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type InvocationContext struct. The zero value has every pointer nil and
// EndInvocation = false.
struct InvocationContext {
  std::string InvocationID;
  std::string Branch;
  adk::Agent* Agent = nullptr;
  bool EndInvocation = false;
  std::shared_ptr<genai::Content> UserContent;
  std::shared_ptr<AgentRunConfig> RunConfig;
  adk::SessionService* SessionService = nullptr;
  std::shared_ptr<adk::Session> Session;

  // Cancel cancels the invocation. As written in the reference it panics
  // ("unimplemented") for every context and every error argument.
  void Cancel(const Err& err);
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

inline void InvocationContext::Cancel(const Err& /*err*/) { GoPanic("unimplemented"); }

// The intended Cancel (adk-python InvocationContext.end_invocation): a copy
// with EndInvocation set, every other field kept; idempotent.
inline InvocationContext EndInvocationSpec(InvocationContext ic) {
  ic.EndInvocation = true;
  return ic;
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// NewInvocationID creates a new flow invocation id: a fresh 36-character UUID.
inline std::string NewInvocationID(UuidSource& uuids) { return uuids.NewString(); }
inline std::string NewInvocationID() { return NewInvocationID(DefaultUuidSource()); }

}  // namespace adk
}  // namespace moonds

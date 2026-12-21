// Port of agent.go: the agent contract.
#pragma once

#include <functional>
#include <memory>
#include <mutex>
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

// context.WithCancelCause: a context whose cancellation carries a cause.
// The first cancellation wins and later ones are no-ops; a nil cause is
// recorded as context.Canceled ("context canceled"). A child derived from an
// already-cancelled parent starts cancelled with context.Canceled.
class CancelCauseContext {
 public:
  explicit CancelCauseContext(const Context& parent) {
    if (parent.cancelled) cause_ = GoError{"context canceled"};
  }
  // ctx.Done() is closed.
  bool Done() const {
    std::lock_guard<std::mutex> lk(mu_);
    return cause_.has_value();
  }
  // context.Cause(ctx): nil while live.
  Err Cause() const {
    std::lock_guard<std::mutex> lk(mu_);
    return cause_;
  }
  // The CancelCauseFunc.
  void Cancel(const Err& cause) {
    std::lock_guard<std::mutex> lk(mu_);
    if (cause_) return;
    cause_ = cause ? *cause : GoError{"context canceled"};
  }
  // The plain context.Context view of this context.
  Context AsContext() const { return Context{Done()}; }

 private:
  mutable std::mutex mu_;
  Err cause_;
};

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
  // The unexported cancel func bound by NewInvocationContext (nil in the
  // zero value).
  std::function<void(const Err&)> cancel;

  // Cancel cancels the invocation. As written in the reference it panics
  // ("unimplemented") for every context and every error argument.
  void Cancel(const Err& err);
  // End ends the invocation and cancels the context bound to it with cause
  // err (first cause wins, nil becomes context.Canceled). It changes no
  // other field. On a context without a bound cancel func it panics, as a
  // call of a nil Go func does.
  void End(const Err& err);
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

inline void InvocationContext::Cancel(const Err& /*err*/) { GoPanic("unimplemented"); }
inline void InvocationContext::End(const Err& err) {
  if (!cancel) GoPanic("invocation context: nil cancel func");
  cancel(err);
}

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

namespace moonds {
namespace adk {
// NewInvocationContext(ctx, agent) derives a cancel-with-cause context from
// ctx and returns it with an InvocationContext bound to it. The invocation id
// is "e-" followed by a fresh uuid; the cancel func is the only other field
// set. As in the reference, the agent argument is not stored: Agent, Branch,
// UserContent, RunConfig, SessionService and Session stay at their zero value.
inline std::pair<std::shared_ptr<CancelCauseContext>, InvocationContext> NewInvocationContext(
    const Context& ctx, adk::Agent* /*agent*/, UuidSource& uuids) {
  auto derived = std::make_shared<CancelCauseContext>(ctx);
  InvocationContext ic;
  ic.InvocationID = "e-" + uuids.NewString();
  ic.cancel = [derived](const Err& cause) { derived->Cancel(cause); };
  return {derived, std::move(ic)};
}
inline std::pair<std::shared_ptr<CancelCauseContext>, InvocationContext> NewInvocationContext(const Context& ctx,
                                                                                            adk::Agent* agent) {
  return NewInvocationContext(ctx, agent, DefaultUuidSource());
}
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
// Branch "agent_1.agent_2.agent_3": a child branch extends its parent by one
// name; the root agent's branch is its own name.
inline std::string ChildBranch(const std::string& parent, const std::string& name) {
  return parent.empty() ? name : parent + "." + name;
}
// An agent on branch `viewer` sees the history recorded on branch `src` iff
// src is a (segment) prefix of viewer, so peer sub-agents are isolated.
inline bool SeesHistoryOf(const std::string& viewer, const std::string& src) { return VisibleTo(src, viewer); }
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
// How one step of an LLM agent call finished.
enum class StepEndKind { kContinue, kFinal, kTransfer, kEndInvocation };
struct StepEnd {
  StepEndKind kind = StepEndKind::kContinue;
  std::string transferTo;  // set iff kind == kTransfer
  // A final response, a transfer, or End stop the agent call.
  bool Stops() const noexcept { return kind != StepEndKind::kContinue; }
};

// An LLM agent call: runs steps in order until one produces a final response,
// a transfer, or End (EndInvocation set / bound context cancelled). Returns
// the outcomes of the steps actually run; maxSteps bounds a runaway loop.
inline std::vector<StepEnd> RunAgentCall(InvocationContext& ic, const std::function<StepEnd(int)>& step,
                                         int maxSteps, const CancelCauseContext* bound = nullptr) {
  std::vector<StepEnd> ran;
  for (int i = 0; i < maxSteps; ++i) {
    StepEnd s = step(i);
    bool ended = ic.EndInvocation || (bound && bound->Done());
    if (ended && s.kind == StepEndKind::kContinue) s.kind = StepEndKind::kEndInvocation;
    ran.push_back(s);
    if (s.Stops()) break;
  }
  return ran;
}

// One step: calls the LLM exactly once, then each tool the response requested,
// in order. The step stops as soon as end_invocation is set — after the LLM
// call or after any tool — and nothing after that point runs. Returns the
// number of tools that ran.
inline int RunStep(InvocationContext& ic, const std::function<std::vector<std::string>()>& callLLM,
                   const std::function<void(const std::string&)>& callTool) {
  std::vector<std::string> requested = callLLM();
  int ran = 0;
  if (ic.EndInvocation) return ran;
  for (const auto& t : requested) {
    callTool(t);
    ++ran;
    if (ic.EndInvocation) break;
  }
  return ran;
}

// An invocation: starting from the root agent, runs agent calls until one
// requests no transfer; `next(a)` is the transfer agent a's call requested.
// Returns the agents called, in order; never empty. maxCalls bounds the chain.
inline std::vector<std::string> RunInvocation(const std::string& root,
                                              const std::function<std::optional<std::string>(const std::string&)>& next,
                                              int maxCalls) {
  std::vector<std::string> calls{root};
  std::string cur = root;
  for (int i = 1; i < maxCalls; ++i) {
    auto to = next(cur);
    if (!to) break;
    cur = *to;
    calls.push_back(cur);
  }
  return calls;
}
}  // namespace adk
}  // namespace moonds

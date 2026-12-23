// Port of server/adka2a/executor.go (v1, deprecated: use server/adka2a/v2).
// NewExecutor wraps an ADK agent as an A2A AgentExecutor (served through an
// A2A request handler) with execution callbacks, an output mode and a
// configurable runner provider.
#pragma once

#include <cstdio>
#include <functional>
#include <memory>
#include <string>
#include <utility>

#include "moonds/adka2a/executor.h"

namespace moonds {
namespace adka2a {
namespace server {

// OutputMode: OutputArtifactPerRun (the default) emits one artifact per
// Runner.Run; OutputArtifactPerEvent one artifact per non-partial event,
// built from the partial events before it: the non-partial event replaces
// the accumulated content and seals the artifact.
enum class OutputMode { ArtifactPerRun, ArtifactPerEvent };

// BeforeExecuteCallback runs before execution starts; it may replace the
// context or abort by returning an error.
using BeforeExecuteCallback = std::function<std::pair<Context, Err>(Context&, const RequestContext&)>;
// AfterEventCallback runs after each ADK event was converted to an A2A event
// (never for errors, which become TaskStateFailed); it may enrich the event's
// metadata or abort by returning an error.
using AfterEventCallback =
    std::function<Err(Context&, const adk::SessionEvent&, a2a::TaskArtifactUpdateEvent& processed)>;
// AfterExecuteCallback runs once execution resolved to its final status
// (completed or failed); it sees the final event and the execution error.
using AfterExecuteCallback = std::function<Err(Context&, a2a::TaskStatusUpdateEvent& final, const Err&)>;
// A2AExecutionCleanupCallback runs after any execution or cancellation,
// completed or failed, with the failure cause (nil on success).
using A2AExecutionCleanupCallback = std::function<void(Context&, const RequestContext&, const Err& cause)>;

// runner.Config: what runner.New builds a runner from.
struct RunnerConfig {
  std::string AppName;
  std::shared_ptr<ExecutorRunner> Agent;  // the agent, already bound to a runner
  std::shared_ptr<ExecutorSessions> SessionService;
};
using RunnerProvider = std::function<Result<std::shared_ptr<ExecutorRunner>>(Context&, const RunnerConfig&)>;

// The default provider: runner.New(RunnerConfig).
inline Result<std::shared_ptr<ExecutorRunner>> NewRunner(Context&, const RunnerConfig& c) {
  if (!c.Agent) return Result<std::shared_ptr<ExecutorRunner>>::Fail(GoError{"runner: agent is required"});
  return Result<std::shared_ptr<ExecutorRunner>>::Ok(c.Agent);
}

// The default cleanup: log the failure cause, if any.
inline A2AExecutionCleanupCallback LogFailureCause(std::function<void(const std::string&)> log = nullptr) {
  if (!log) log = [](const std::string& s) { std::fprintf(stderr, "%s\n", s.c_str()); };
  return [log](Context&, const RequestContext& r, const Err& cause) {
    if (cause) log("a2a execution of task " + r.TaskID + " failed: " + cause->msg);
  };
}

struct ExecutorConfig {
  // Ignored when RunnerProvider is set.
  adka2a::server::RunnerConfig RunnerConfig;
  adka2a::server::RunnerProvider RunnerProvider;
  adka2a::server::OutputMode OutputMode = OutputMode::ArtifactPerRun;
  BeforeExecuteCallback BeforeExecute;
  AfterEventCallback AfterEvent;
  AfterExecuteCallback AfterExecute;
  A2AExecutionCleanupCallback ExecutionCleanup;
  // A nil result of a converter drops the part intentionally.
  adka2a::GenAIPartConverter GenAIPartConverter;
  adka2a::A2APartConverter A2APartConverter;
};

class ServerExecutor : public AgentExecutor {
 public:
  explicit ServerExecutor(ExecutorConfig cfg) : cfg_(std::move(cfg)) {
    if (!cfg_.RunnerProvider) cfg_.RunnerProvider = NewRunner;
    if (!cfg_.ExecutionCleanup) cfg_.ExecutionCleanup = LogFailureCause();
  }
  const ExecutorConfig& Config() const noexcept { return cfg_; }

  Err Execute(Context& ctx0, const RequestContext& req, EventQueue& q) override {
    Err cause = ExecuteInner(ctx0, req, q);
    cfg_.ExecutionCleanup(ctx0, req, cause ? cause : failure_);
    return cause;
  }

  Err Cancel(Context& ctx, const RequestContext& req, EventQueue& q) override {
    if (req.TaskID.empty() && !req.StoredTask) return GoError{"no task provided"};
    Err e = q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Canceled, true));
    cfg_.ExecutionCleanup(ctx, req, e ? e : Err(GoError{"task canceled"}));
    return e;
  }

 private:
  Err ExecuteInner(Context& ctx0, const RequestContext& req, EventQueue& q) {
    failure_.reset();
    Context ctx = ctx0;
    if (cfg_.BeforeExecute) {
      auto r = cfg_.BeforeExecute(ctx, req);
      if (r.second) return r.second;
      ctx = r.first;
    }
    if (!req.Message) return GoError{"message not provided"};
    if (!req.StoredTask) {
      auto s = NewStatusUpdate(req, a2a::TaskState::Submitted, false);
      s.Status.Message = req.Message;
      if (Err e = q.Write(ctx, s)) return e;
    }
    auto runner = cfg_.RunnerProvider(ctx, cfg_.RunnerConfig);
    if (!runner.ok()) return Finish(ctx, req, q, a2a::TaskState::Failed, runner.error());
    if (Err e = q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Working, false))) return e;
    genai::PartsContent msg;
    msg.Role = "user";
    for (const auto& p : req.Message->Parts)
      if (auto g = cfg_.A2APartConverter ? cfg_.A2APartConverter(p) : ToGenAIPart(p)) msg.Parts.push_back(g);
    auto run = runner.value()->Run(ctx, "A2A_USER_" + req.ContextID, req.ContextID, msg);
    if (!run.ok()) return Finish(ctx, req, q, a2a::TaskState::Failed, run.error());

    int artifactN = 0;
    bool open = false, inputRequired = false;
    Err stop, writeErr;
    std::string llmError;
    if (run.value())
      run.value()([&](SessionEventPtr ev, Err err) {
        if (err) {
          stop = err;
          return false;
        }
        if (!ev) return true;
        if (!ev->ErrorCode.empty()) llmError = ev->ErrorMessage.empty() ? ev->ErrorCode : ev->ErrorMessage;
        if (!ev->LongRunningToolIDs.empty()) inputRequired = true;
        a2a::TaskArtifactUpdateEvent u;
        u.TaskID = req.TaskID;
        u.ContextID = req.ContextID;
        if (ev->Content)
          for (const auto& p : ev->Content->Parts) {
            if (!p) continue;
            if (cfg_.GenAIPartConverter) {
              if (auto a = cfg_.GenAIPartConverter(*p)) u.Artifact.Parts.push_back(*a);
            } else {
              u.Artifact.Parts.push_back(ToA2APart(*p));
            }
          }
        if (u.Artifact.Parts.empty()) return true;
        if (cfg_.OutputMode == OutputMode::ArtifactPerRun) {
          u.Artifact.ID = "adk-run-" + req.TaskID;
          u.Append = open;
          open = true;
        } else {
          u.Artifact.ID = "adk-event-" + req.TaskID + "-" + std::to_string(artifactN);
          if (ev->Partial) {
            u.Append = open;  // partial events extend the current artifact
            open = true;
          } else {
            u.Append = false;  // the full event replaces the accumulated content
            u.LastChunk = true;
            open = false;
            ++artifactN;  // and seals it
          }
        }
        if (cfg_.AfterEvent)
          if (Err e = cfg_.AfterEvent(ctx, *ev, u)) {
            stop = e;
            return false;
          }
        if ((writeErr = q.Write(ctx, u))) return false;
        return true;
      });
    if (writeErr) return writeErr;
    if (stop) return Finish(ctx, req, q, a2a::TaskState::Failed, stop);
    if (open) {
      a2a::TaskArtifactUpdateEvent last;
      last.TaskID = req.TaskID;
      last.ContextID = req.ContextID;
      last.Artifact.ID = cfg_.OutputMode == OutputMode::ArtifactPerRun
                             ? "adk-run-" + req.TaskID
                             : "adk-event-" + req.TaskID + "-" + std::to_string(artifactN);
      last.Append = true;
      last.LastChunk = true;
      if (Err e = q.Write(ctx, last)) return e;
    }
    if (!llmError.empty()) return Finish(ctx, req, q, a2a::TaskState::Failed, GoError{llmError});
    return Finish(ctx, req, q, inputRequired ? a2a::TaskState::InputRequired : a2a::TaskState::Completed,
                  std::nullopt);
  }

  // Writes the final status after AfterExecuteCallback saw it.
  Err Finish(Context& ctx, const RequestContext& req, EventQueue& q, a2a::TaskState st, const Err& cause) {
    failure_ = cause;
    auto fin = NewStatusUpdate(req, st, true, cause ? cause->msg : "");
    if (cfg_.AfterExecute)
      if (Err e = cfg_.AfterExecute(ctx, fin, cause)) return e;
    return q.Write(ctx, fin);
  }

  ExecutorConfig cfg_;
  Err failure_;
};

// NewExecutor(config): the deprecated v1 constructor.
inline std::shared_ptr<ServerExecutor> NewExecutor(ExecutorConfig cfg) {
  return std::make_shared<ServerExecutor>(std::move(cfg));
}

}  // namespace server
}  // namespace adka2a
}  // namespace moonds

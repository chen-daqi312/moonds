// Port of adka2a/executor.go: Executor, the A2A AgentExecutor that runs an
// ADK agent and translates its session events to A2A events:
//  1. no task referenced → TaskStatusUpdateEvent(Submitted);
//  2. right before the runner → TaskStatusUpdateEvent(Working);
//  3. each session event with content → TaskArtifactUpdateEvent{Append};
//  4. after the last one, if an artifact was produced → an empty
//     TaskArtifactUpdateEvent{Append, LastChunk};
//  5. TaskStatusUpdateEvent(Failed) on an LLM error code, else
//     (InputRequired) on a long-running tool call, else (Completed).
#pragma once

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/a2a/a2a.h"
#include "moonds/adk/remoteagent/utils.h"
#include "moonds/adk/session_event.h"
#include "moonds/adka2a/parts.h"

namespace moonds {
namespace adka2a {

using adk::Context;
using adk::Err;
using adk::Result;
using adk::SessionEventPtr;
using SessionEventStream = iter::Seq2<SessionEventPtr, Err>;

// a2asrv.RequestContext.
struct RequestContext {
  std::string TaskID;
  std::string ContextID;
  std::shared_ptr<a2a::Task> StoredTask;
  std::shared_ptr<a2a::Message> Message;
};

// eventqueue.Queue.
class EventQueue {
 public:
  virtual ~EventQueue() = default;
  virtual Err Write(Context& ctx, const a2a::Event& ev) = 0;
};

// a2asrv.AgentExecutor.
class AgentExecutor {
 public:
  virtual ~AgentExecutor() = default;
  virtual Err Execute(Context& ctx, const RequestContext& req, EventQueue& q) = 0;
  virtual Err Cancel(Context& ctx, const RequestContext& req, EventQueue& q) = 0;
};

// The session service the executor prepares sessions with.
class ExecutorSessions {
 public:
  virtual ~ExecutorSessions() = default;
  virtual Err Get(Context& ctx, const std::string& app, const std::string& user, const std::string& id) = 0;
  virtual Err Create(Context& ctx, const std::string& app, const std::string& user, const std::string& id) = 0;
};

// runner.Runner as the executor drives it.
class ExecutorRunner {
 public:
  virtual ~ExecutorRunner() = default;
  virtual Result<SessionEventStream> Run(Context& ctx, const std::string& userID, const std::string& sessionID,
                                         const genai::PartsContent& msg) = 0;
};

struct ExecutorConfig {
  std::string AppName;
  std::shared_ptr<ExecutorRunner> Runner;
  std::shared_ptr<ExecutorSessions> Sessions;
  adka2a::GenAIPartConverter GenAIPartConverter;
  adka2a::A2APartConverter A2APartConverter;
};

inline a2a::TaskStatusUpdateEvent NewStatusUpdate(const RequestContext& r, a2a::TaskState s, bool final,
                                                  std::string text = "") {
  a2a::TaskStatusUpdateEvent u;
  u.TaskID = r.TaskID;
  u.ContextID = r.ContextID;
  u.Status.State = s;
  u.Final = final;
  if (!text.empty()) {
    u.Status.Message = std::make_shared<a2a::Message>();
    u.Status.Message->Role = a2a::Role::Agent;
    u.Status.Message->Parts = {a2a::Part::TextPart(std::move(text))};
  }
  return u;
}

class Executor : public AgentExecutor {
 public:
  explicit Executor(ExecutorConfig cfg) : cfg_(std::move(cfg)) {}

  Err Execute(Context& ctx, const RequestContext& req, EventQueue& q) override {
    if (!req.Message) return GoError{"message not provided"};
    if (!req.StoredTask) {
      a2a::TaskStatusUpdateEvent s = NewStatusUpdate(req, a2a::TaskState::Submitted, false);
      s.Status.Message = req.Message;
      if (Err e = q.Write(ctx, s)) return e;
    }
    std::string user = "A2A_USER_" + req.ContextID;
    if (Err e = PrepareSession(ctx, user, req.ContextID)) return e;
    if (Err e = q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Working, false))) return e;
    return Process(ctx, req, q, user);
  }

  // Cancel: no task → "no task provided"; otherwise one Canceled update.
  Err Cancel(Context& ctx, const RequestContext& req, EventQueue& q) override {
    if (req.TaskID.empty() && !req.StoredTask) return GoError{"no task provided"};
    return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Canceled, true));
  }

  // prepareSession: nothing when Get succeeds; otherwise Create.
  Err PrepareSession(Context& ctx, const std::string& user, const std::string& id) {
    if (!cfg_.Sessions) return std::nullopt;
    if (!cfg_.Sessions->Get(ctx, cfg_.AppName, user, id)) return std::nullopt;
    if (Err e = cfg_.Sessions->Create(ctx, cfg_.AppName, user, id))
      return GoError{"failed to create a session: " + e->msg};
    return std::nullopt;
  }

  // The artifact update a session event becomes; fails when a part cannot be
  // encoded. nullopt when the event carries no part.
  Result<std::optional<a2a::TaskArtifactUpdateEvent>> ToArtifactUpdate(const RequestContext& req,
                                                                       const adk::SessionEvent& ev) const {
    using R = Result<std::optional<a2a::TaskArtifactUpdateEvent>>;
    a2a::TaskArtifactUpdateEvent u;
    u.TaskID = req.TaskID;
    u.ContextID = req.ContextID;
    u.Artifact.ID = ArtifactID(req);
    u.Append = true;
    if (ev.Content)
      for (const auto& p : ev.Content->Parts) {
        if (!p) continue;
        if ((p->FunctionCall && !adk::remoteagent::detail::Encodable(p->FunctionCall->Args)) ||
            (p->FunctionResponse && !adk::remoteagent::detail::Encodable(p->FunctionResponse->Response)))
          return R::Fail(GoError{"failed to convert part: unserializable value"});
        if (cfg_.GenAIPartConverter) {
          if (auto a = cfg_.GenAIPartConverter(*p)) u.Artifact.Parts.push_back(*a);
        } else {
          u.Artifact.Parts.push_back(ToA2APart(*p));
        }
      }
    if (u.Artifact.Parts.empty()) return R::Ok(std::nullopt);
    return R::Ok(u);
  }

  static std::string ArtifactID(const RequestContext& req) { return "adk-artifact-" + req.TaskID; }

 private:
  // process: a runner error or a conversion error enqueues Failed and
  // returns nil; a queue write error is returned.
  Err Process(Context& ctx, const RequestContext& req, EventQueue& q, const std::string& user) {
    if (!cfg_.Runner) return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Failed, true, "runner not configured"));
    genai::PartsContent msg;
    msg.Role = "user";
    for (const auto& p : req.Message->Parts)
      if (auto g = cfg_.A2APartConverter ? cfg_.A2APartConverter(p) : ToGenAIPart(p)) msg.Parts.push_back(g);
    auto run = cfg_.Runner->Run(ctx, user, req.ContextID, msg);
    if (!run.ok()) return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Failed, true, run.error()->msg));
    bool artifacts = false, failed = false, inputRequired = false;
    std::string failMsg;
    Err writeErr, stopErr;
    if (run.value())
      run.value()([&](SessionEventPtr ev, Err err) {
        if (err) {
          stopErr = err;
          return false;
        }
        if (!ev) return true;
        auto u = ToArtifactUpdate(req, *ev);
        if (!u.ok()) {
          stopErr = u.error();
          return false;
        }
        if (u.value()) {
          if ((writeErr = q.Write(ctx, *u.value()))) return false;
          artifacts = true;
        }
        if (!ev->ErrorCode.empty()) {
          failed = true;
          failMsg = ev->ErrorMessage.empty() ? ev->ErrorCode : ev->ErrorMessage;
        } else if (!ev->LongRunningToolIDs.empty()) {
          inputRequired = true;
        }
        return true;
      });
    if (writeErr) return writeErr;
    if (stopErr) return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Failed, true, stopErr->msg));
    if (artifacts) {
      a2a::TaskArtifactUpdateEvent last;
      last.TaskID = req.TaskID;
      last.ContextID = req.ContextID;
      last.Artifact.ID = ArtifactID(req);
      last.Append = true;
      last.LastChunk = true;
      if (Err e = q.Write(ctx, last)) return e;
    }
    if (failed) return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Failed, true, failMsg));
    if (inputRequired) return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::InputRequired, true));
    return q.Write(ctx, NewStatusUpdate(req, a2a::TaskState::Completed, true));
  }

  ExecutorConfig cfg_;
};

}  // namespace adka2a
}  // namespace moonds

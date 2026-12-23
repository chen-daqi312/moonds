// Port of runner/run_node.go: buildRunnerNode, runNode and its invocation
// lifecycle (user message, plugins, agent node, compaction hook).
#pragma once
#include <algorithm>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/event.h"
#include "moonds/adk/runner/agent_node.h"
#include "moonds/adk/runner/app_runner.h"
#include "moonds/adk/runner/runner_uc77.h"
#include "moonds/adk/session.h"

namespace moonds {
namespace adk {
namespace runner {

// buildRunnerNode: nil agent -> error, otherwise newAgentNode(a).
inline Result<AgentNode> BuildAgentNode(adk::Agent* a) {
  if (!a) return Result<AgentNode>::Fail(GoError{"node runtime: agent cannot be nil"});
  return Result<AgentNode>::Ok(NewAgentNode(a));
}

// The single-node workflow START -> node.
struct SingleNodeWorkflow {
  std::string Name;
  std::vector<std::pair<std::string, std::string>> Edges;
  // workflow.WithRootWrapper(): node names are not stamped with a prefix.
  bool RootWrapper = false;
  AgentNode Node;
};

inline SingleNodeWorkflow NewSingleNodeWorkflow(AgentNode node, bool rootWrapper) {
  SingleNodeWorkflow wf;
  wf.Name = "runner";
  wf.Edges = {{"START", node.Name}};
  wf.RootWrapper = rootWrapper;
  wf.Node = std::move(node);
  return wf;
}

// The name events of the node are stamped with.
inline std::string StampedNodeName(const SingleNodeWorkflow& wf) {
  return wf.RootWrapper ? wf.Node.Name : wf.Name + "/" + wf.Node.Name;
}

// The author of compaction summary events.
inline const std::string& CompactionAuthor() {
  static const std::string a = "compaction";
  return a;
}

// One compaction runtime per invocation: every CompactionInterval
// invocations it summarizes the latest CompactionInterval + OverlapSize
// invocations into one summary event appended to the session.
class CompactionRuntime {
 public:
  explicit CompactionRuntime(std::shared_ptr<CompactionConfig> cfg) : cfg_(std::move(cfg)) {}
  int Summaries() const noexcept { return summaries_; }

  Err Compact(Context& ctx, Session& s, const std::vector<std::shared_ptr<Event>>& history, UuidSource& ids,
              Clock& clock, const std::string& invocationID) {
    std::vector<std::string> invocations;
    for (const auto& e : history)
      if (e && e->Author != CompactionAuthor() &&
          std::find(invocations.begin(), invocations.end(), e->InvocationID) == invocations.end())
        invocations.push_back(e->InvocationID);
    const int n = static_cast<int>(invocations.size());
    if (n == 0 || n % cfg_->CompactionInterval != 0) return std::nullopt;
    const int keep = std::min(n, cfg_->CompactionInterval + cfg_->OverlapSize);
    std::set<std::string> window(invocations.end() - keep, invocations.end());
    std::vector<std::shared_ptr<Event>> events;
    for (const auto& e : history)
      if (e && e->Author != CompactionAuthor() && window.count(e->InvocationID)) events.push_back(e);
    auto summary = cfg_->Summarizer->Summarize(ctx, events);
    if (!summary.ok()) return summary.error();
    auto ev = NewEvent(ids, clock, invocationID);
    ev->Author = CompactionAuthor();
    ev->LLMResponse = std::make_shared<LLMResponse>();
    ev->LLMResponse->Content = std::make_shared<genai::Content>(genai::Content{"model", {summary.value()}});
    ++summaries_;
    return s.AppendEvent(ctx, ev);
  }

 private:
  std::shared_ptr<CompactionConfig> cfg_;
  int summaries_ = 0;
};

struct RunNodeRequest {
  adk::Agent* Agent = nullptr;
  std::shared_ptr<adk::Session> Session;
  // The session's events as stored (read when needed).
  std::function<std::vector<std::shared_ptr<Event>>()> History;
  runner::PluginManager* Plugins = nullptr;
  std::shared_ptr<CompactionConfig> Compaction;
  RunOptions Options;
  std::shared_ptr<genai::Content> Message;
  UuidSource* Ids = nullptr;
  adk::Clock* Clock = nullptr;
};

// What one runNode invocation did, for callers that want to observe it.
struct RunNodeTrace {
  std::string InvocationID;
  std::shared_ptr<CompactionRuntime> Runtime;
  bool InvocationFailed = false;
  int CompactAttempts = 0;
  bool EarlyExit = false;
};

// runNode: one invocation as an event stream.
// - the agent runs as the single node of START -> node, with the root wrapper;
// - the user message is appended to the session (on_user_message first) and,
//   with yieldUserMessage, yielded before the agent runs;
// - before_run may end the invocation early; the plugin manager is told;
// - any event with an error marks the invocation failed;
// - compaction is deferred: it runs once when the stream ends, however it
//   ends (consumer stop, early exit, error), and never for a failed one.
inline Result<EventStream> RunNode(Context& ctx, RunNodeRequest req, std::shared_ptr<RunNodeTrace> trace = nullptr) {
  auto built = BuildAgentNode(req.Agent);
  if (!built.ok()) return Result<EventStream>::Fail(*built.error());
  if (!trace) trace = std::make_shared<RunNodeTrace>();
  auto wf = NewSingleNodeWorkflow(built.value(), true);
  EventStream s = [ctxp = &ctx, req = std::move(req), wf, trace](
                      const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
    Context& ctx = *ctxp;
    UuidSource& ids = req.Ids ? *req.Ids : DefaultUuidSource();
    adk::Clock& clock = req.Clock ? *req.Clock : DefaultClock();
    // The compaction runtime is allocated before the invocation context.
    std::shared_ptr<CompactionRuntime> rt =
        req.Compaction ? std::make_shared<CompactionRuntime>(req.Compaction) : nullptr;
    trace->Runtime = rt;
    const std::string invID = NewInvocationID(ids);
    trace->InvocationID = invID;
    bool invocationFailed = false;
    bool compacted = false;
    auto compactOnce = [&] {
      ++trace->CompactAttempts;
      trace->InvocationFailed = invocationFailed;
      if (compacted) return;
      compacted = true;
      if (invocationFailed || !rt || !req.Session) return;
      std::vector<std::shared_ptr<Event>> history =
          req.History ? req.History() : std::vector<std::shared_ptr<Event>>{};
      (void)rt->Compact(ctx, *req.Session, history, ids, clock, invID);
    };
    struct Deferred {
      std::function<void()> f;
      ~Deferred() {
        try {
          f();
        } catch (...) {
        }
      }
    } deferred{compactOnce};

    std::shared_ptr<NodeContent> userNode;
    if (req.Message) {
      // appendMessageToSession, after on_user_message.
      genai::Content msg = req.Plugins ? req.Plugins->RunOnUserMessage(*req.Message) : *req.Message;
      auto ev = NewEvent(ids, clock, invID);
      ev->Author = "user";
      ev->LLMResponse = std::make_shared<LLMResponse>();
      ev->LLMResponse->Content = std::make_shared<genai::Content>(msg);
      if (!req.Options.stateDelta.empty()) {
        EventAction a;
        a.StateDelta = req.Options.stateDelta;
        ev->Actions.push_back(std::move(a));
      }
      if (req.Session)
        if (Err e = req.Session->AppendEvent(ctx, ev)) {
          invocationFailed = true;
          yield(nullptr, e);
          return;
        }
      if (req.Options.yieldUserMessage && !yield(ev, std::nullopt)) return;
      userNode = std::make_shared<NodeContent>();
      userNode->Role = msg.role;
      for (const auto& t : msg.parts) userNode->Parts.push_back(std::make_shared<NodePart>(NodePart{t, nullptr}));
    }
    // before_run.
    if (req.Plugins)
      if (auto c = req.Plugins->RunBeforeRun()) {
        auto ev = NewEvent(ids, clock, invID);
        ev->Author = wf.Node.Name;
        ev->LLMResponse = std::make_shared<LLMResponse>();
        ev->LLMResponse->Content = c;
        if (req.Session) (void)req.Session->AppendEvent(ctx, ev);
        trace->EarlyExit = true;
        req.Plugins->NotifyEarlyExit();
        yield(ev, std::nullopt);
        return;
      }
    // The agent node.
    std::vector<std::shared_ptr<Event>> history = req.History ? req.History() : std::vector<std::shared_ptr<Event>>{};
    NodeInput in = userNode ? NodeInput{userNode} : NodeInput{};
    auto out = RunAgentNodeBody(ctx, wf.Node, NodeContext{}, &history, userNode.get(), in);
    if (!out.ok()) {
      invocationFailed = true;
      yield(nullptr, out.error());
      return;
    }
    out.value()([&](std::shared_ptr<Event> e, Err err) {
      if (err) invocationFailed = true;
      if (e && !err) {
        if (e->InvocationID.empty()) e->InvocationID = invID;
        if (e->Author.empty()) e->Author = StampedNodeName(wf);
        if (req.Session)
          if (Err ae = req.Session->AppendEvent(ctx, e)) {
            invocationFailed = true;
            return yield(e, ae);
          }
      }
      return yield(e, err);
    });
  };
  return Result<EventStream>::Ok(std::move(s));
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds

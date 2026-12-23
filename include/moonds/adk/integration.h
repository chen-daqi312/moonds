// EinsteinOSIntegration: how Runner, Agent, Session, Event, Tool and
// LLMRequest compose, as checks over the real adk types.
#pragma once
#include <algorithm>
#include <any>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/event.h"
#include "moonds/adk/session.h"
#include "moonds/adk/tool.h"

namespace moonds {
namespace adk {

// runner.Run: createSession -> buildContext -> runAgent -> appendEvent.
enum class PipelineStep { CreateSession = 0, BuildContext = 1, RunAgent = 2, AppendEvent = 3, Done = 4 };
constexpr int StepOrder(PipelineStep s) noexcept { return static_cast<int>(s); }

// Records the steps of one run and checks they happened in pipeline order.
class PipelineTrace {
 public:
  void Record(PipelineStep s) { steps_.push_back(s); }
  const std::vector<PipelineStep>& Steps() const { return steps_; }
  // Every recorded step is at or after the previous one; RunAgent/AppendEvent
  // may repeat (one AppendEvent per yielded event), CreateSession and
  // BuildContext happen once, before any RunAgent.
  bool Ordered() const {
    for (std::size_t i = 1; i < steps_.size(); ++i) {
      int a = StepOrder(steps_[i - 1]), b = StepOrder(steps_[i]);
      bool loop = steps_[i - 1] == PipelineStep::AppendEvent && steps_[i] == PipelineStep::RunAgent;
      if (b < a && !loop) return false;
      if (b == a && b < StepOrder(PipelineStep::RunAgent)) return false;
    }
    return true;
  }

 private:
  std::vector<PipelineStep> steps_;
};

// Every event of one invocation carries that invocation's id (the empty
// sequence is trivially tagged).
inline bool TaggedWith(const std::string& invID, const std::vector<std::shared_ptr<Event>>& evs) {
  return std::all_of(evs.begin(), evs.end(), [&](const auto& e) { return e && e->InvocationID == invID; });
}

// The consumer of an EventStream sees a prefix of what the agent produced.
template <class T>
bool IsPrefix(const std::vector<T>& sub, const std::vector<T>& full) {
  return sub.size() <= full.size() && std::equal(sub.begin(), sub.end(), full.begin());
}

// StateDelta accumulation across events, in FIFO order: later deltas win.
inline EventState FoldDeltas(EventState st, const std::vector<std::shared_ptr<Event>>& evs) {
  for (const auto& e : evs)
    if (e)
      for (const auto& a : e->Actions) st.ApplyDelta(a.StateDelta);
  return st;
}

// The tool -> LLM link: a function response resolves to the call whose id
// equals its FunctionCallID.
inline std::optional<genai::FunctionCall> IDLink(const std::vector<genai::FunctionCall>& calls,
                                                 const genai::FunctionResponse& resp) {
  return ResolveCall(calls, resp);
}

// The session keeps the full history; NumRecentEvents only limits what Get
// returns (0 = all), and the recent slice is a suffix of the history.
inline std::pair<std::vector<std::shared_ptr<Event>>, std::vector<std::shared_ptr<Event>>> HistRecent(
    const std::vector<std::shared_ptr<Event>>& evs, int n) {
  SessionGetRequest req;
  req.NumRecentEvents = n;
  return {evs, req.Select(evs)};
}

}  // namespace adk
}  // namespace moonds

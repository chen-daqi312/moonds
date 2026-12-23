// EinsteinOSIntegration: Runner -> Session -> Agent -> Event -> Tool, checked
// against the real InMemorySessionService and tool-id helpers.
#include <any>
#include <string>
#include <vector>
#include "moonds/adk/agent.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/integration.h"
#include "check.h"
using namespace moonds::adk;
using EvList = std::vector<std::shared_ptr<Event>>;

static std::shared_ptr<Event> Ev(const std::string& inv, std::map<std::string, std::any> delta = {}) {
  auto e = NewEvent(inv);
  e->Author = "agent";
  EventAction a;
  a.StateDelta = std::move(delta);
  e->Actions.push_back(a);
  return e;
}
static std::string S(const EventState& st, const std::string& k) {
  auto v = st.Get(k);
  return v ? std::any_cast<std::string>(*v) : std::string("<none>");
}

int main() {
  Context ctx;
  InMemorySessionService mem;
  PipelineTrace trace;

  // runner.Run: createSession -> buildContext -> runAgent -> appendEvent*.
  trace.Record(PipelineStep::CreateSession);
  auto created = mem.Create(ctx, SessionCreateRequest{"app", "u", "s1", std::nullopt});
  CHECK(created.ok());
  auto session = created.value();
  trace.Record(PipelineStep::BuildContext);
  const std::string inv = NewInvocationID();
  // The agent's stream: every event tagged with this invocation, with deltas.
  EvList produced = {Ev(inv, {{"k", std::string("1")}}), Ev(inv, {{"k", std::string("2")}, {"j", std::string("x")}}),
                     Ev(inv), Ev(inv, {{"j", std::string("y")}})};
  EvList delivered;
  for (const auto& e : produced) {
    trace.Record(PipelineStep::RunAgent);
    CHECK(!mem.AppendEvent(ctx, SessionAppendEventRequest{session.get(), e}));
    trace.Record(PipelineStep::AppendEvent);
    delivered.push_back(e);
    if (delivered.size() == 3) break;  // the consumer stops early
  }
  trace.Record(PipelineStep::Done);
  CHECK(trace.Ordered());
  CHECK(StepOrder(PipelineStep::CreateSession) < StepOrder(PipelineStep::BuildContext));
  CHECK(StepOrder(PipelineStep::BuildContext) < StepOrder(PipelineStep::RunAgent));
  CHECK(StepOrder(PipelineStep::RunAgent) < StepOrder(PipelineStep::AppendEvent));
  PipelineTrace wrong;
  wrong.Record(PipelineStep::RunAgent);
  wrong.Record(PipelineStep::CreateSession);
  CHECK(!wrong.Ordered());
  PipelineTrace twice;
  twice.Record(PipelineStep::CreateSession);
  twice.Record(PipelineStep::CreateSession);
  CHECK(!twice.Ordered());

  // Tagging: all events of one invocation carry its id; empty is tagged.
  EvList stored = mem.Events("app", "u", "s1");
  CHECK(stored.size() == 3);
  CHECK(TaggedWith(inv, stored));
  CHECK(TaggedWith(inv, {}));
  auto other = Ev(NewInvocationID());
  CHECK(other->InvocationID != inv);
  CHECK(!TaggedWith(inv, EvList{stored[0], other}));

  // Stream prefix: what the consumer saw (and the session stored) is a prefix.
  CHECK(IsPrefix(delivered, produced));
  CHECK(IsPrefix(stored, produced));
  CHECK(IsPrefix(EvList{produced[0]}, delivered));
  CHECK(!IsPrefix(EvList{produced[1]}, produced));

  // State deltas accumulate FIFO; the session's state equals the fold.
  EventState folded = FoldDeltas(EventState{}, stored);
  EventState live = mem.State("app", "u", "s1");
  CHECK(S(folded, "k") == "2" && S(folded, "j") == "x");
  CHECK(S(live, "k") == S(folded, "k") && S(live, "j") == S(folded, "j") && live.size() == folded.size());
  CHECK(FoldDeltas(EventState{}, {}).size() == 0);
  // fold(a ++ b) = fold(fold(a), b).
  EvList a(stored.begin(), stored.begin() + 1), b(stored.begin() + 1, stored.end());
  CHECK(S(FoldDeltas(FoldDeltas(EventState{}, a), b), "k") == S(folded, "k"));
  CHECK(S(FoldDeltas(EventState{}, a), "k") == "1");
  // Appending the 4th event extends the state.
  CHECK(!mem.AppendEvent(ctx, SessionAppendEventRequest{session.get(), produced[3]}));
  CHECK(S(mem.State("app", "u", "s1"), "j") == "y");

  // Tool -> LLM link via FunctionCallID.
  std::vector<moonds::genai::FunctionCall> calls = AssignFunctionCallIDs(
      {{"", "search"}, {"llm-7", "fetch"}}, [](std::size_t i) { return "adk-" + std::to_string(i); });
  ToolContext tc = ToolContext::ForCall(nullptr, calls[0].id);
  auto resp = RespondTo(calls[0], "ok");
  CHECK(resp.id == tc.FunctionCallID);
  auto link = IDLink(calls, resp);
  CHECK(link && link->name == "search" && link->id == "adk-0");
  CHECK(IDLink(calls, RespondTo(calls[1], "r"))->name == "fetch");
  CHECK(!IDLink(calls, moonds::genai::FunctionResponse{"nope", "x", ""}));

  // History vs recent: history kept; 0 = all; n > 0 = last n, a suffix.
  EvList all = mem.Events("app", "u", "s1");
  CHECK(all.size() == 4);
  auto hr0 = HistRecent(all, 0);
  CHECK(hr0.first == all && hr0.second == all);
  for (int n = 1; n <= 6; ++n) {
    auto hr = HistRecent(all, n);
    CHECK(hr.first == all);
    CHECK(hr.second.size() <= static_cast<std::size_t>(n));
    CHECK(std::equal(hr.second.rbegin(), hr.second.rend(), all.rbegin()));
  }
  // The real service: Get with NumRecentEvents limits the view, not the store.
  auto got = mem.GetWithEvents(ctx, SessionGetRequest{"app", "u", "s1", 2, Time{}});
  CHECK(got.ok() && got.value().second.size() == 2 && got.value().second.back() == all.back());
  CHECK(mem.Events("app", "u", "s1").size() == 4);
  CHECK_EXIT("einsteinos_integration_test");
}

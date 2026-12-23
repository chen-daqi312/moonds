// Unit uc77548bb9c, module EventModel (event.go): behaviour of the event fields.
#include <algorithm>
#include <chrono>
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/event_model.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
struct FixedClock : Clock {
  Time t;
  Time Now() override { return t; }
};
EventAction Act(bool skip, std::string to, bool esc, std::map<std::string, std::any> d) {
  EventAction a;
  a.SkipSummarization = skip;
  a.TransferToAgent = std::move(to);
  a.Escalate = esc;
  a.StateDelta = std::move(d);
  return a;
}
}  // namespace

int main() {
  // NewEvent: fresh uuid, given invocation id, current time, the rest empty.
  CounterUuidSource ids;
  FixedClock clk;
  clk.t = Time(std::chrono::seconds(1700000000));
  auto e = NewEvent(ids, clk, "inv");
  auto f = NewEvent(ids, clk, "inv");
  CHECK(e->ID.size() == 36 && e->ID != f->ID && e->InvocationID == "inv" && e->Time == clk.t);
  CHECK(e->Author.empty() && e->Branch.empty() && e->Actions.empty() && !e->LLMResponse && e->LongRunningToolIDs.empty());

  // Transfer, escalation, neither.
  Event tr, esc, both, plain;
  tr.Actions = {Act(false, "helper", false, {})};
  esc.Actions = {Act(false, "", true, {})};
  both.Actions = {Act(false, "", true, {}), Act(false, "peer", false, {})};
  CHECK(NextController(tr, "me", "boss") == "helper");
  CHECK(NextController(esc, "me", "boss") == "boss");
  CHECK(NextController(both, "me", "boss") == "peer");
  CHECK(NextController(plain, "me", "boss") == "me");
  // SkipSummarization: no summarizing call, meaningful only on responses.
  EventAction skip = Act(true, "", false, {});
  CHECK(!CallsModelToSummarize(skip) && SkipWellFormed(true, skip) && !SkipWellFormed(false, skip));

  // StateDelta overwrites exactly its keys, across all actions in order.
  EventState s({{"a", std::any(1)}, {"b", std::any(2)}});
  Event d;
  d.Actions = {Act(false, "", false, {{"a", std::any(10)}}), Act(false, "", false, {{"a", std::any(11)}, {"c", std::any(3)}})};
  ApplyEvent(s, d);
  CHECK(std::any_cast<int>(*s.Get("a")) == 11 && std::any_cast<int>(*s.Get("b")) == 2 &&
        std::any_cast<int>(*s.Get("c")) == 3);
  CHECK(s.size() == 3);

  // Author / branch ancestry a1.a2.a3.
  CHECK(ClassifyAuthor("user").is_user && !ClassifyAuthor("agent_1").is_user);
  CHECK(BranchDescendsFrom("a1.a2.a3", "a1.a2") && BranchDescendsFrom("a1.a2", "a1.a2"));
  CHECK(!BranchDescendsFrom("a1.a2", "a1.a2.a3") && !BranchDescendsFrom("a1.x.a3", "a1.a2"));

  // Long-running ids only on function-call events.
  e->LongRunningToolIDs = {"c1"};
  CHECK(IsLongRunning(*e, "c1") && !IsLongRunning(*f, "c1"));

  // EventStream: every early stop delivers a prefix.
  std::vector<std::pair<std::shared_ptr<Event>, Err>> produced;
  for (int i = 0; i < 5; ++i) produced.push_back({NewEvent(ids, clk, "inv"), std::nullopt});
  auto st = EventStreamOf(produced);
  for (std::size_t k = 0; k <= 6; ++k) {
    auto got = Consume(st, k);
    CHECK(got.size() == std::min<std::size_t>(k, 5));
    for (std::size_t i = 0; i < got.size(); ++i) CHECK(got[i] == produced[i].first);
  }
  CHECK_EXIT("adk_event_model_behavior_test");
}

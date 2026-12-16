#include <any>
#include <string>
#include "moonds/adk/event.h"
#include "check.h"
using namespace moonds::adk;

struct FixedClock : Clock {
  Time t;
  Time Now() override { return t; }
};

int main() {
  CounterUuidSource ids;
  FixedClock clk;
  clk.t = Time(std::chrono::seconds(1000));
  // NewEvent: invocation id and time set, everything else zero.
  auto e1 = NewEvent(ids, clk, "inv-1");
  CHECK(e1->InvocationID == "inv-1" && e1->Time == clk.t && e1->ID.size() == 36);
  CHECK(e1->LongRunningToolIDs.empty() && e1->Author.empty() && e1->Branch.empty() && e1->Actions.empty() &&
        !e1->LLMResponse);
  auto e2 = NewEvent(ids, clk, "inv-2");
  CHECK(e1->ID != e2->ID);
  auto r1 = NewEvent("x"), r2 = NewEvent("x");
  CHECK(r1->ID != r2->ID && r1->ID.size() == 36);
  // Drain: all events when no error; stops at first error.
  CHECK(Drain(EventStreamOf({{e1, std::nullopt}, {e2, std::nullopt}})).first.size() == 2);
  CHECK(!Drain(EventStreamOf({{e1, std::nullopt}})).second);
  auto d = Drain(EventStreamOf({{e1, std::nullopt}, {e2, MakeErr("boom")}, {e1, std::nullopt}}));
  CHECK(d.first.size() == 1 && d.first[0] == e1 && d.second && d.second->msg == "boom");
  CHECK(Drain(EventStream{}).first.empty());
  // Long-running ids.
  auto isFC = [](const LLMResponse* r) { return r != nullptr && r->Content != nullptr; };
  CHECK(LongRunningWellFormed(isFC, *e1));
  e1->LongRunningToolIDs = {"call-7"};
  CHECK(IsLongRunning(*e1, "call-7") && !IsLongRunning(*e1, "call-8"));
  CHECK(!LongRunningWellFormed(isFC, *e1));
  e1->LLMResponse = std::make_shared<LLMResponse>();
  e1->LLMResponse->Content = std::make_shared<moonds::genai::Content>();
  CHECK(LongRunningWellFormed(isFC, *e1));
  // Author.
  CHECK(ClassifyAuthor("user").is_user);
  auto ak = ClassifyAuthor("planner");
  CHECK(!ak.is_user && ak.agent == "planner");
  // Branch.
  CHECK(RenderBranch({"agent_1", "agent_2", "agent_3"}) == "agent_1.agent_2.agent_3");
  CHECK(ParseBranch("agent_1.agent_2.agent_3") == BranchPath({"agent_1", "agent_2", "agent_3"}));
  BranchPath p{"root"};
  CHECK(VisibleTo(p, p));
  CHECK(VisibleTo(p, ChildBranch(p, "a")));
  CHECK(!VisibleTo(ChildBranch(p, "a"), ChildBranch(p, "b")));
  CHECK(!VisibleTo(ChildBranch(p, "a"), p));
  CHECK(VisibleTo("root", "root.a.b") && !VisibleTo("root.a", "root.ab"));
  // Transitivity on a chain.
  CHECK(VisibleTo("r", "r.a") && VisibleTo("r.a", "r.a.b") && VisibleTo("r", "r.a.b"));
  // EventAction zero and transfer.
  EventAction a;
  CHECK(!TransferTarget(a) && !a.Escalate && !a.SkipSummarization && a.StateDelta.empty());
  a.TransferToAgent = "helper";
  CHECK(TransferTarget(a) && *TransferTarget(a) == "helper");
  // Skip summarization.
  EventAction z;
  CHECK(CallsModelToSummarize(z) && SkipWellFormed(false, z));
  z.SkipSummarization = true;
  CHECK(!CallsModelToSummarize(z) && !SkipWellFormed(false, z) && SkipWellFormed(true, z));
  // EventState: delta overrides, absent keys preserved, empty delta no-op.
  EventState st({{"k", std::any(1)}, {"keep", std::any(std::string("v"))}});
  st.ApplyDelta({{"k", std::any(2)}, {"new", std::any(3)}});
  CHECK(std::any_cast<int>(*st.Get("k")) == 2 && std::any_cast<int>(*st.Get("new")) == 3);
  CHECK(std::any_cast<std::string>(*st.Get("keep")) == "v" && !st.Get("missing"));
  auto before = st.size();
  st.ApplyDelta({});
  CHECK(st.size() == before);
  CHECK_EXIT("adk_event_test");
}

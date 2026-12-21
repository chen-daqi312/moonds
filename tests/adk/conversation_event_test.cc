// Unit ub30ffd1448, module ConversationEvent (event.go): one group per
// sentence of the module's "Source semantics".
#include <chrono>
#include <string>
#include "check.h"
#include "moonds/adk/event.h"
using namespace moonds::adk;

struct FixedClock : Clock {
  Time t;
  explicit FixedClock(Time at) : t(at) {}
  Time Now() override { return t; }
};

int main() {
  // 1. NewEvent sets exactly ID (fresh uuid), InvocationID and Time.
  {
    CounterUuidSource ids(3), ref(3);
    FixedClock clk(Time(std::chrono::seconds(1700000000)));
    auto e = NewEvent(ids, clk, "e-inv");
    CHECK(e->ID == ref.NewString() && e->InvocationID == "e-inv" && e->Time == clk.t);
    CHECK(e->LongRunningToolIDs.empty() && e->Author.empty() && e->Branch.empty());
    CHECK(e->Actions.empty() && !e->LLMResponse);
    auto f = NewEvent(ids, clk, "e-inv");
    CHECK(f->ID != e->ID);
    auto g = NewEvent("x");
    CHECK(g->ID.size() == 36 && g->InvocationID == "x" && g->Time != Time{});
  }
  // 2. LongRunningToolIDs is only meaningful on a function-call event.
  {
    auto isCall = [](const LLMResponse* r) {
      return r && r->Content && !r->Content->parts.empty() && r->Content->parts[0].rfind("call:", 0) == 0;
    };
    Event e;
    CHECK(LongRunningWellFormed(isCall, e));
    e.LongRunningToolIDs = {"c1"};
    CHECK(!LongRunningWellFormed(isCall, e));
    e.LLMResponse = std::make_shared<LLMResponse>();
    e.LLMResponse->Content = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"model", {"call:search"}});
    CHECK(LongRunningWellFormed(isCall, e));
    CHECK(IsLongRunning(e, "c1") && !IsLongRunning(e, "c2"));
  }
  // 3. Branch: dotted parent/child; visible iff the event's branch is a prefix.
  {
    CHECK(RenderBranch({"agent_1", "agent_2", "agent_3"}) == "agent_1.agent_2.agent_3");
    CHECK(ParseBranch("agent_1.agent_2") == (BranchPath{"agent_1", "agent_2"}));
    CHECK(VisibleTo("root", "root.a") && VisibleTo("", "root.a") && VisibleTo("root.a", "root.a"));
    CHECK(!VisibleTo("root.a", "root.b") && !VisibleTo("root.b", "root.a"));
    CHECK(!VisibleTo("root.a", "root"));
    CHECK(!VisibleTo("root.a", "root.ab"));
  }
  // 4. EventAction: "" = no transfer; SkipSummarization; StateDelta overrides.
  {
    EventAction none;
    CHECK(!TransferTarget(none) && !Escalates(none) && !none.SkipSummarization && none.StateDelta.empty());
    EventAction to;
    to.TransferToAgent = "billing";
    CHECK(TransferTarget(to) == std::string("billing"));
    Event e;
    CHECK(!TransferOf(e));
    EventAction other;
    other.TransferToAgent = "refunds";
    e.Actions = {none, to, other};
    CHECK(TransferOf(e) == std::string("billing"));
    EventAction skip;
    skip.SkipSummarization = true;
    CHECK(!NeedsSummarization(true, skip) && !NeedsSummarization(false, skip));
    CHECK(NeedsSummarization(true, none) && !NeedsSummarization(false, none));
    EventAction esc;
    esc.Escalate = true;
    CHECK(Escalates(esc));
    EventState st({{"k", std::any(1)}, {"keep", std::any(std::string("v"))}});
    st.ApplyDelta({{"k", std::any(2)}, {"new", std::any(3)}});
    CHECK(std::any_cast<int>(*st.Get("k")) == 2 && std::any_cast<int>(*st.Get("new")) == 3);
    CHECK(std::any_cast<std::string>(*st.Get("keep")) == "v" && st.size() == 3);
    st.ApplyDelta({});
    CHECK(st.size() == 3);
  }
  // 5. EventStream = iter.Seq2[*Event, error].
  {
    auto a = std::make_shared<Event>(), b = std::make_shared<Event>();
    a->ID = "a";
    b->ID = "b";
    auto s = EventStreamOf({{a, std::nullopt}, {nullptr, MakeErr("transient")}, {b, std::nullopt}});
    auto [evs, errs] = Events(s);
    CHECK(evs.size() == 2 && evs[0]->ID == "a" && evs[1]->ID == "b");
    CHECK(errs.size() == 1 && errs[0].msg == "transient");
    auto drained = Drain(s);
    CHECK(drained.first.size() == 1 && drained.second == MakeErr("transient"));
    CHECK(Events(EventStream()).first.empty());
  }
  CHECK_EXIT("adk_conversation_event_test");
}

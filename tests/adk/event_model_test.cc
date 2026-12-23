// Unit uc77548bb9c, module EventModel (event.go).
#include <string>
#include "moonds/adk/event.h"
#include "moonds/adk/event_action.h"
#include "check.h"
using namespace moonds::adk;
int main(){
  CounterUuidSource ids;auto&clk=DefaultClock();
  auto e1=NewEvent(ids,clk,"inv-1");
  CHECK(e1->InvocationID=="inv-1"&&e1->ID.size()==36);
  CHECK(e1->LongRunningToolIDs.empty()&&e1->Author.empty()&&e1->Branch.empty()&&e1->Actions.empty());
  auto e2=NewEvent(ids,clk,"inv-2");CHECK(e1->ID!=e2->ID);
  CHECK(LongRunningWellFormed([](const LLMResponse*r){return r&&r->Content.get();},*e1));
  e1->LongRunningToolIDs={"call-1"};
  CHECK(IsLongRunning(*e1,"call-1")&&!IsLongRunning(*e1,"other"));
  CHECK(ClassifyAuthor("user").is_user&&!ClassifyAuthor("x").is_user);
  CHECK(RenderBranch({"p","c"})=="p.c");
  CHECK(ParseBranch("p.c")==BranchPath({"p","c"}));
  EventAction zero;CHECK(!zero.Escalate&&!zero.SkipSummarization&&zero.StateDelta.empty()&&!TransferTarget(zero));
  EventAction tr;tr.TransferToAgent="helper";CHECK(TransferTarget(tr)&&*TransferTarget(tr)=="helper");
  EventState st({{"a",std::any(1)},{"b",std::any(2)}});
  st.ApplyDelta({{"a",std::any(99)},{"c",std::any(3)}});
  CHECK(std::any_cast<int>(*st.Get("a"))==99&&std::any_cast<int>(*st.Get("b"))==2&&!st.Get("missing"));
  auto d=Drain(EventStreamOf({{e1,std::nullopt},{e2,MakeErr("stop")}}));
  CHECK(d.first.size()==1&&d.second&&d.second->msg=="stop");
  CHECK(Drain(EventStreamOf({{e1,std::nullopt},{e2,std::nullopt}})).first.size()==2);
  CHECK_EXIT("adk_event_model_test");
}

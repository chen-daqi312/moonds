// Unit uf506b4edf5, module AgentNew (agent/agent.go). One CHECK group per
// sentence of the semantics.
#include "check.h"
#include "moonds/adk/agent_new.h"
using namespace moonds; using namespace moonds::adk;
namespace ag = moonds::adk::agent;
using ag::Config; using ag::New;using ag::CallbackContext;using ag::CallbackResult;
using ag::BeforeResult;using ag::BeforeKind;using ag::AfterResult;using ag::AfterKind;
using ag::ICState;using ag::ICDelta;using ag::WithICDelta;using ag::validConfigName;
using ag::noDupSubAgents;using ag::runBefores;using ag::runAfters;
namespace {
std::shared_ptr<genai::Content> Txt(const std::string& s)
{ return std::make_shared<genai::Content>(genai::Content{"model",{s}}); }
std::shared_ptr<ag::Agent> Leaf(const std::string& n, int* runs=nullptr) {
  Config c; c.Name=n;
  c.Run=[runs,n](Context&,InvocationContext*) {
    if (runs) ++*runs;
    auto e=NewEvent("i"); e->Author=n;
    return Result<EventStream>::Ok(EventStreamOf({{e,std::nullopt}})); };
  return New(c).value();
}
std::vector<std::string> Authors(ag::Agent& a, InvocationContext* ic, Err* er) {
  Context ctx{}; auto r=a.Run(ctx,ic);
  auto [evs,e]=Drain(r.value()); *er=e;
  std::vector<std::string> out;
  for (auto& ev: evs) out.push_back(ev->Author+(
      ev->LLMResponse && ev->LLMResponse->Content ? ":"+ev->LLMResponse->Content->parts[0]:""));
  return out;
}
}
int main() {
  CHECK(!New(Config{}).ok());
  Config u; u.Name="user"; CHECK(!New(u).ok());
  CHECK(validConfigName("a") && !validConfigName("") && !validConfigName("user"));
  Config d; d.Name="p"; d.SubAgents={Leaf("x"),Leaf("x")};
  auto dd=New(d); CHECK(!dd.ok() && dd.error()->msg.find("\"x\" appears multiple times")!=std::string::npos);
  CHECK((noDupSubAgents({"a","b"}) && !noDupSubAgents({"a","b","a"})));
  Config nn; nn.Name="p"; nn.SubAgents={nullptr}; CHECK(!New(nn).ok());
  auto gc=Leaf("gc"); Config m; m.Name="mid"; m.SubAgents={gc}; auto mm=New(m).value();
  Config ro; ro.Name="root"; ro.SubAgents={mm,Leaf("b")}; auto rr=New(ro).value();
  CHECK(rr->SubAgents().size()==2 && mm->Parent()==rr.get() && gc->Parent()==mm.get());
  CHECK(rr->FindAgent("root")==rr.get() && rr->FindAgent("gc")==gc.get());
  CHECK(rr->FindSubAgent("root")==nullptr && rr->FindSubAgent("gc")==gc.get());
  int runs=0,later=0; Config bc; bc.Name="a";
  bc.Run=[&runs](Context&,InvocationContext*) {
    ++runs; auto e=NewEvent("i"); e->Author="a";
    return Result<EventStream>::Ok(EventStreamOf({{e,std::nullopt}})); };
  bc.BeforeAgentCallbacks={[](CallbackContext&){ return CallbackResult{nullptr,std::nullopt}; },
    [](CallbackContext&){ return CallbackResult{Txt("cached"),std::nullopt}; },
    [&later](CallbackContext&){ ++later; return CallbackResult{nullptr,std::nullopt}; }};
  Err err;
  CHECK(Authors(*New(bc).value(),nullptr,&err)==std::vector<std::string>{"a:cached"}
        && runs==0 && later==0 && !err);
  bc.BeforeAgentCallbacks={[](CallbackContext&){ return CallbackResult{nullptr,GoError{"denied"}}; }};
  CHECK(Authors(*New(bc).value(),nullptr,&err).empty() && err && err->msg=="denied");
  bc.BeforeAgentCallbacks={[](CallbackContext&){ return CallbackResult{nullptr,std::nullopt}; }};
  CHECK(Authors(*New(bc).value(),nullptr,&err)==std::vector<std::string>{"a"} && runs==1);
  bc.BeforeAgentCallbacks.clear(); later=0;
  bc.AfterAgentCallbacks={[](CallbackContext&){ return CallbackResult{nullptr,std::nullopt}; },
    [](CallbackContext&){ return CallbackResult{Txt("post"),std::nullopt}; },
    [&later](CallbackContext&){ ++later; return CallbackResult{Txt("no"),std::nullopt}; }};
  CHECK(Authors(*New(bc).value(),nullptr,&err)==(std::vector<std::string>{"a","a:post"}) && later==0);
  bc.AfterAgentCallbacks={[](CallbackContext&){ return CallbackResult{Txt("x"),GoError{"af"}}; }};
  CHECK(Authors(*New(bc).value(),nullptr,&err)==std::vector<std::string>{"a"} && err && err->msg=="af");
  bool sawEnd=false;
  bc.AfterAgentCallbacks={[&sawEnd](CallbackContext& cc){
    cc.IC.End(std::nullopt); sawEnd=cc.ended && cc.IC.EndInvocation;
    return CallbackResult{nullptr,std::nullopt}; }};
  int pc=0; InvocationContext par; par.InvocationID="p-1";
  par.cancel=[&pc](const Err&){ ++pc; };
  Authors(*New(bc).value(),&par,&err); CHECK(sawEnd && pc==0 && !par.EndInvocation && !err);
  CHECK(runBefores({})==BeforeResult{});
  CHECK(runBefores({{BeforeKind::proceed,""},{BeforeKind::skip,"c"}})==(BeforeResult{BeforeKind::skip,"c"}));
  CHECK(runAfters({})==AfterResult{});
  CHECK(runAfters({{AfterKind::noEvent,""},{AfterKind::newEvent,"c"}})==(AfterResult{AfterKind::newEvent,"c"}));
  ICState s; s.IC.InvocationID="id"; s.IC.Branch="root"; s.IsolationScope="s0";
  CHECK(WithICDelta(s,nullptr).IC.Branch=="root");
  ICDelta d1; d1.Branch="root.a"; ICState s1=WithICDelta(s,&d1);
  CHECK(s1.IC.Branch=="root.a" && s1.IC.InvocationID=="id");
  ICDelta d2; d2.IsolationScope="s2"; ICState s2=WithICDelta(s1,&d2);
  CHECK(s2.IC.Branch=="root.a" && s2.IsolationScope=="s2" && s2.IC.InvocationID=="id");
  CHECK_EXIT("agent_new");
}

// Port of agent/agent.go (HEAD 9171bd6b): Agent tree interface (SubAgents,
// FindAgent, FindSubAgent), New with its name + duplicate-subagent guards,
// BeforeAgentCallback / AfterAgentCallback short-circuit semantics, and
// invocationContext.WithICDelta.
#pragma once
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>
#include "moonds/adk/agent.h"
#include "moonds/adk/event.h"
#include "moonds/adk/llm.h"
namespace moonds { namespace adk { namespace agent {
struct CallbackContext { std::string AgentName; InvocationContext IC; bool ended = false; };
using CallbackResult = std::pair<std::shared_ptr<genai::Content>, Err>;
using BeforeAgentCallback = std::function<CallbackResult(CallbackContext&)>;
using AfterAgentCallback  = std::function<CallbackResult(CallbackContext&)>;
using RunFunc = std::function<Result<EventStream>(Context&, InvocationContext*)>;
class Agent;
// Config.Name must be non-empty and != "user" (reserved).
// SubAgents must have distinct names; ADK auto-sets each child's parent.
// BeforeAgentCallback: first non-nil content or error skips run and remaining.
// AfterAgentCallback: first non-nil content creates a new event and skips rest.
// Ending the invocation inside an after-callback has no effect on the parent.
struct Config {
  std::string Name, Description;
  std::vector<std::shared_ptr<Agent>> SubAgents;
  std::vector<BeforeAgentCallback> BeforeAgentCallbacks;
  std::vector<AfterAgentCallback>  AfterAgentCallbacks;
  RunFunc Run;
};
inline bool validName(const std::string& n) { return !n.empty(); }
inline bool notUser(const std::string& n)   { return n != "user"; }
inline bool validConfigName(const std::string& n) { return validName(n) && notUser(n); }
inline bool noDupSubAgents(const std::vector<std::string>& names) {
  std::set<std::string> seen;
  for (const auto& n : names) if (!seen.insert(n).second) return false;
  return true;
}
enum class BeforeKind { proceed, skip, err };
struct BeforeResult {
  BeforeKind kind = BeforeKind::proceed; std::string payload;
  bool operator==(const BeforeResult& o) const { return kind==o.kind && payload==o.payload; }
};
inline BeforeResult runBefores(const std::vector<BeforeResult>& r) {
  for (const auto& x : r) if (x.kind != BeforeKind::proceed) return x;
  return {};
}
enum class AfterKind { noEvent, newEvent, err };
struct AfterResult {
  AfterKind kind = AfterKind::noEvent; std::string payload;
  bool operator==(const AfterResult& o) const { return kind==o.kind && payload==o.payload; }
};
inline AfterResult runAfters(const std::vector<AfterResult>& r) {
  for (const auto& x : r) if (x.kind != AfterKind::noEvent) return x;
  return {};
}
struct ICDelta {
  std::optional<std::shared_ptr<genai::Content>> UserContent;
  std::optional<std::string> Branch, IsolationScope;
};
struct ICState { InvocationContext IC; std::string IsolationScope; };
inline ICState WithICDelta(ICState s, const ICDelta* d) {
  if (!d) return s;
  if (d->UserContent)    s.IC.UserContent  = *d->UserContent;
  if (d->Branch)         s.IC.Branch       = *d->Branch;
  if (d->IsolationScope) s.IsolationScope  = *d->IsolationScope;
  return s;
}
class Agent : public adk::Agent, public std::enable_shared_from_this<Agent> {
 public:
  std::string Name() const override { return cfg_.Name; }
  std::string Description() const override { return cfg_.Description; }
  const std::vector<std::shared_ptr<Agent>>& SubAgents() const { return cfg_.SubAgents; }
  Agent* Parent() const { return parent_; }
  Agent* FindAgent(const std::string& n) { return Name()==n ? this : FindSubAgent(n); }
  Agent* FindSubAgent(const std::string& n) {
    for (const auto& s : cfg_.SubAgents) if (Agent* f=s->FindAgent(n)) return f;
    return nullptr;
  }
  Result<EventStream> Run(Context& ctx, InvocationContext* par) override {
    auto self=shared_from_this(); Context* c=&ctx;
    InvocationContext ic=par ? *par : InvocationContext{}; ic.Agent=this;
    EventStream s=[self,c,ic](const std::function<bool(std::shared_ptr<Event>,Err)>& yield) {
      auto emit=[&](const std::shared_ptr<genai::Content>& c) {
        auto e=NewEvent(ic.InvocationID); e->Author=self->Name(); e->Branch=ic.Branch;
        e->LLMResponse=std::make_shared<LLMResponse>(); e->LLMResponse->Content=c; yield(e,std::nullopt);
      };
      for (const auto& cb : self->cfg_.BeforeAgentCallbacks) {
        CallbackContext cc={self->Name(),ic,false}; auto [cont,err]=cb(cc);
        if (err) { yield(nullptr,err); return; } if (cont) { emit(cont); return; }
      }
      if (self->cfg_.Run) {
        InvocationContext ric=ic; auto r=self->cfg_.Run(*c,&ric);
        if (!r.ok()) { yield(nullptr,t.error()); return; }
        bool st=true;
        if (r.value()) r.value()([&](std::shared_ptr<Event> e, Err er){ if(!yield(std::move(e),er)){st=false;return false;} return true; });
        if (!st) return;
      }
      for (const auto& cb : self->cfg_.AfterAgentCallbacks) {
        CallbackContext cc={self->Name(),ic,false};
        cc.IC.cancel=[&cc](const Err&){ cc.ended=true; cc.IC.EndInvocation=true; };
        auto [cont,err]=cb(cc); if (err) { yield(nullptr,err); return; } if (cont) { emit(cont); return; }
      }
    };
    return Result<EventStream>::Ok(std::move(s));
  }
 private:
  friend Result<std::shared_ptr<Agent>> New(Config);
  explicit Agent(Config c):cfg_(std::move(c)){}
  Config cfg_; Agent* parent_=nullptr;
};
inline Result<std::shared_ptr<Agent>> New(Config cfg) {
  if (!validName(cfg.Name)) return Result<std::shared_ptr<Agent>>::Fail(GoError{"agent name must not be empty"});
  if (!notUser(cfg.Name)) return Result<std::shared_ptr<Agent>>::Fail(GoError{"agent name \"user\" is reserved for end-user input"});
  std::set<std::string> seen;
  for (const auto& s : cfg.SubAgents) {
    if (!s) return Result<std::shared_ptr<Agent>>::Fail(GoError{"nil sub-agent of agent \""+cfg.Name+"\""});
    if (!seen.insert(s->Name()).second) return Result<std::shared_ptr<Agent>>::Fail(GoError{"error creating agent \""+cfg.Name+"\": subagent \""+s->Name()+"\" appears multiple times in subAgents"});
  }
  auto a=std::shared_ptr<Agent>(new Agent(std::move(cfg)));
  for (const auto& s : a->cfg_.SubAgents) s->parent_=a.get();
  return Result<std::shared_ptr<Agent>>::Ok(a);
}
} } }

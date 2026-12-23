// Shared fixture for the agent-context wrapper tests: a fully populated
// NodeContext (agent, session, artifacts, memory, scheduler, tool call id,
// confirmation, ancestors) and a log capture.
#pragma once

#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/agentctx/context.h"

namespace fixture {
using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::agentctx;

struct Named : Agent {
  std::string Name() const override { return "worker"; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context&, adk::InvocationContext*) override { return Result<EventStream>::Fail(GoError{"x"}); }
};
struct Mem : Memory {
  Result<std::vector<std::string>> Search(Context&, const std::string& q) override {
    return Result<std::vector<std::string>>::Ok({"hit:" + q});
  }
};
struct Sched : SubScheduler {};
struct Key {
  int v;
  bool operator==(const Key& o) const { return v == o.v; }
};

struct World {
  Named agent;
  std::shared_ptr<SessionView> session = std::make_shared<SessionView>();
  std::shared_ptr<InMemoryArtifacts> arts = std::make_shared<InMemoryArtifacts>();
  std::shared_ptr<Sched> sched = std::make_shared<Sched>();
  std::shared_ptr<EventActions> actions = std::make_shared<EventActions>();
  std::shared_ptr<ToolConfirmation> confirmation = std::make_shared<ToolConfirmation>();
  std::shared_ptr<InvocationCtx> ic;
  std::shared_ptr<NodeContext> node;
  std::vector<std::string> logs;

  World() {
    session->ID = "s1";
    session->AppName = "app";
    session->UserID = "u1";
    InvocationCtx::Config cfg;
    cfg.Context = Ctx::WithValue(Ctx::Background(), Key{1}, std::string("v"));
    cfg.Agent = &agent;
    cfg.Artifacts = arts;
    cfg.Memory = std::make_shared<Mem>();
    cfg.Session = session;
    cfg.InvocationID = "e-7";
    cfg.Branch = "root.worker";
    cfg.UserContent = std::make_shared<genai::Content>(genai::Content{"user", {"q"}});
    cfg.SubScheduler = sched;
    cfg.OutputForAncestors = {"/root"};
    ic = InvocationCtx::New(cfg);
    confirmation->Confirmed = true;
    node = NodeContext::New(ic, actions, "call-1", confirmation);
    LogSink() = [this](const std::string& m) { logs.push_back(m); };
  }
  ~World() { LogSink() = nullptr; }
  bool LoggedOnce(const std::string& msg) {
    bool ok = logs.size() == 1 && logs[0] == msg;
    logs.clear();
    return ok;
  }
};
}  // namespace fixture

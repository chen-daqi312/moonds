// ServerA2AExecutor (server/adka2a/executor.go, v1): callbacks, output modes
// and SCfg defaults.
#include "moonds/adka2a/server_executor.h"

#include "check.h"

using namespace moonds;
using namespace moonds::adka2a;
using namespace moonds::adka2a::server;
using SCfg = moonds::adka2a::server::ExecutorConfig;

namespace {
struct Q : EventQueue {
  std::vector<a2a::Event> evs;
  Err Write(Context&, const a2a::Event& e) override {
    evs.push_back(e);
    return std::nullopt;
  }
  std::vector<a2a::TaskArtifactUpdateEvent> Arts() const {
    std::vector<a2a::TaskArtifactUpdateEvent> v;
    for (const auto& e : evs)
      if (auto* a = std::get_if<a2a::TaskArtifactUpdateEvent>(&e)) v.push_back(*a);
    return v;
  }
  a2a::TaskState Last() const { return std::get<a2a::TaskStatusUpdateEvent>(evs.back()).Status.State; }
};
struct Runner : ExecutorRunner {
  std::vector<std::pair<SessionEventPtr, Err>> script;
  Result<SessionEventStream> Run(Context&, const std::string&, const std::string&, const genai::PartsContent&) override {
    return Result<SessionEventStream>::Ok(iter::FromPairs<SessionEventPtr, Err>(script));
  }
};
SessionEventPtr Text(const std::string& t, bool partial) {
  auto e = std::make_shared<adk::SessionEvent>();
  e->Partial = partial;
  e->Content = std::make_shared<genai::PartsContent>();
  e->Content->Parts = {genai::Part::NewText(t)};
  return e;
}
}  // namespace

int main() {
  Context ctx;
  RequestContext req;
  req.TaskID = "t";
  req.ContextID = "c";
  req.Message = std::make_shared<a2a::Message>();
  auto runner = std::make_shared<Runner>();
  runner->script = {{Text("p1", true), std::nullopt}, {Text("p2", true), std::nullopt},
                    {Text("full", false), std::nullopt}, {Text("next", false), std::nullopt}};
  // Defaults: OutputArtifactPerRun, runner.New(RunnerConfig), cleanup logs.
  std::vector<std::string> logs;
  SCfg cfg;
  cfg.RunnerConfig.Agent = runner;
  auto def = NewExecutor(cfg);
  CHECK(def->Config().OutputMode == OutputMode::ArtifactPerRun);
  Q q;
  CHECK(!def->Execute(ctx, req, q));
  auto arts = q.Arts();
  CHECK(arts.size() == 5);
  for (std::size_t i = 0; i < arts.size(); ++i) CHECK(arts[i].Artifact.ID == "adk-run-t");
  CHECK(!arts[0].Append && arts[1].Append && arts[4].LastChunk);
  CHECK(q.Last() == a2a::TaskState::Completed);
  // PerEvent: partials extend, the full event replaces and seals.
  cfg.OutputMode = OutputMode::ArtifactPerEvent;
  Q qe;
  NewExecutor(cfg)->Execute(ctx, req, qe);
  auto pe = qe.Arts();
  CHECK(pe.size() == 4);
  CHECK(pe[0].Artifact.ID == pe[1].Artifact.ID && pe[1].Append && pe[2].Artifact.ID == pe[0].Artifact.ID);
  CHECK(!pe[2].Append && pe[2].LastChunk);
  CHECK(pe[3].Artifact.ID != pe[2].Artifact.ID && pe[3].LastChunk);
  // RunnerConfig ignored with a RunnerProvider.
  bool provided = false;
  SCfg pc;
  pc.RunnerProvider = [&](Context&, const RunnerConfig&) {
    provided = true;
    return Result<std::shared_ptr<ExecutorRunner>>::Ok(runner);
  };
  Q qp;
  CHECK(!NewExecutor(pc)->Execute(ctx, req, qp) && provided);
  // Default provider without agent → Failed.
  Q qn;
  NewExecutor(SCfg{})->Execute(ctx, req, qn);
  CHECK(qn.Last() == a2a::TaskState::Failed);
  // BeforeExecute error aborts before anything is written.
  SCfg bc = cfg;
  bc.BeforeExecute = [](Context& c, const RequestContext&) { return std::pair<Context, Err>{c, GoError{"denied"}}; };
  Q qb;
  CHECK(NewExecutor(bc)->Execute(ctx, req, qb)->msg == "denied" && qb.evs.empty());
  // AfterEvent: only for converted events, may enrich; errors → Failed.
  int afterEvents = 0;
  SCfg ac = cfg;
  ac.AfterEvent = [&](Context&, const adk::SessionEvent&, a2a::TaskArtifactUpdateEvent& u) {
    ++afterEvents;
    u.Meta["seen"] = jsonschema::Value(true);
    return Err();
  };
  runner->script = {{Text("a", false), std::nullopt}, {nullptr, GoError{"boom"}}};
  Q qa;
  NewExecutor(ac)->Execute(ctx, req, qa);
  CHECK(afterEvents == 1 && qa.Arts()[0].Meta.count("seen"));
  CHECK(qa.Last() == a2a::TaskState::Failed);
  // AfterExecute sees the final event and the error.
  Err seenErr;
  a2a::TaskState seenState = a2a::TaskState::Unknown;
  SCfg xc = cfg;
  xc.AfterExecute = [&](Context&, a2a::TaskStatusUpdateEvent& fin, const Err& e) {
    seenErr = e;
    seenState = fin.Status.State;
    return Err();
  };
  Q qx;
  NewExecutor(xc)->Execute(ctx, req, qx);
  CHECK(seenErr && seenErr->msg == "boom" && seenState == a2a::TaskState::Failed);
  // Cleanup: default logs the cause; custom overrides; runs on cancel too.
  SCfg lc = cfg;
  lc.ExecutionCleanup = LogFailureCause([&](const std::string& s) { logs.push_back(s); });
  Q ql;
  NewExecutor(lc)->Execute(ctx, req, ql);
  CHECK(logs.size() == 1 && logs[0].find("boom") != std::string::npos);
  int cleanups = 0;
  SCfg cc = cfg;
  cc.ExecutionCleanup = [&](Context&, const RequestContext&, const Err&) { ++cleanups; };
  auto ce = NewExecutor(cc);
  runner->script = {};
  Q qc;
  ce->Execute(ctx, req, qc);
  ce->Cancel(ctx, req, qc);
  CHECK(cleanups == 2 && qc.Last() == a2a::TaskState::Canceled);
  // Part converters: nil drops the part.
  SCfg dc = cfg;
  dc.GenAIPartConverter = [](const genai::Part&) { return std::shared_ptr<a2a::Part>(); };
  runner->script = {{Text("dropped", false), std::nullopt}};
  Q qd;
  NewExecutor(dc)->Execute(ctx, req, qd);
  CHECK(qd.Arts().empty());
  CHECK_EXIT("adk_server_a2a_executor_test");
}

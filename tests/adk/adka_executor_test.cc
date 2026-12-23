// AdkaExecutor (adka2a/executor.go): the five translation rules and errors.
#include "moonds/adka2a/executor.h"

#include <limits>

#include "check.h"

using namespace moonds;
using namespace moonds::adka2a;

namespace {
struct Q : EventQueue {
  std::vector<a2a::Event> evs;
  int failAt = -1;
  Err Write(Context&, const a2a::Event& e) override {
    if (static_cast<int>(evs.size()) == failAt) return GoError{"queue closed"};
    evs.push_back(e);
    return std::nullopt;
  }
  a2a::TaskState StateAt(std::size_t i) const { return std::get<a2a::TaskStatusUpdateEvent>(evs[i]).Status.State; }
  bool IsArtifact(std::size_t i) const { return std::holds_alternative<a2a::TaskArtifactUpdateEvent>(evs[i]); }
};
struct Sessions : ExecutorSessions {
  bool exists = false, createFails = false;
  int creates = 0;
  Err Get(Context&, const std::string&, const std::string&, const std::string&) override {
    return exists ? Err() : Err(GoError{"not found"});
  }
  Err Create(Context&, const std::string&, const std::string&, const std::string&) override {
    ++creates;
    return createFails ? Err(GoError{"db down"}) : Err();
  }
};
struct Runner : ExecutorRunner {
  std::vector<std::pair<SessionEventPtr, Err>> script;
  bool fail = false;
  Result<SessionEventStream> Run(Context&, const std::string&, const std::string&, const genai::PartsContent&) override {
    if (fail) return Result<SessionEventStream>::Fail(GoError{"no agent"});
    return Result<SessionEventStream>::Ok(iter::FromPairs<SessionEventPtr, Err>(script));
  }
};
SessionEventPtr Text(const std::string& t) {
  auto e = std::make_shared<adk::SessionEvent>();
  e->Content = std::make_shared<genai::PartsContent>();
  e->Content->Parts = {genai::Part::NewText(t)};
  return e;
}
}  // namespace

int main() {
  Context ctx;
  RequestContext req;
  req.TaskID = "t1";
  req.ContextID = "c1";
  req.Message = std::make_shared<a2a::Message>();
  req.Message->Parts = {a2a::Part::TextPart("hi")};
  auto sessions = std::make_shared<Sessions>();
  auto runner = std::make_shared<Runner>();
  runner->script = {{Text("a"), std::nullopt}, {Text("b"), std::nullopt}};
  Executor ex({"app", runner, sessions, nullptr, nullptr});
  // Rules 1-5 (Completed).
  Q q;
  CHECK(!ex.Execute(ctx, req, q));
  CHECK(q.evs.size() == 6);
  CHECK(q.StateAt(0) == a2a::TaskState::Submitted);
  CHECK(q.StateAt(1) == a2a::TaskState::Working);
  CHECK(q.IsArtifact(2) && std::get<a2a::TaskArtifactUpdateEvent>(q.evs[2]).Append);
  CHECK(q.IsArtifact(3));
  auto& last = std::get<a2a::TaskArtifactUpdateEvent>(q.evs[4]);
  CHECK(last.Append && last.LastChunk && last.Artifact.Parts.empty());
  CHECK(q.StateAt(5) == a2a::TaskState::Completed);
  CHECK(sessions->creates == 1);  // prepareSession created it
  // Stored task: no Submitted; existing session: no Create.
  sessions->exists = true;
  req.StoredTask = std::make_shared<a2a::Task>();
  Q q2;
  CHECK(!ex.Execute(ctx, req, q2));
  CHECK(q2.StateAt(0) == a2a::TaskState::Working && sessions->creates == 1);
  // No artifacts → no LastChunk.
  runner->script = {};
  Q q3;
  ex.Execute(ctx, req, q3);
  CHECK(q3.evs.size() == 2 && q3.StateAt(1) == a2a::TaskState::Completed);
  // LLM error code → Failed; long running → InputRequired.
  auto err = Text("bad");
  err->ErrorCode = "500";
  runner->script = {{err, std::nullopt}};
  Q q4;
  ex.Execute(ctx, req, q4);
  CHECK(q4.StateAt(q4.evs.size() - 1) == a2a::TaskState::Failed);
  auto lr = Text("wait");
  lr->LongRunningToolIDs = {"call-1"};
  runner->script = {{lr, std::nullopt}};
  Q q5;
  ex.Execute(ctx, req, q5);
  CHECK(q5.StateAt(q5.evs.size() - 1) == a2a::TaskState::InputRequired);
  // Run error → Failed, nil returned.
  runner->script = {{Text("x"), std::nullopt}, {nullptr, GoError{"model crashed"}}};
  Q q6;
  CHECK(!ex.Execute(ctx, req, q6));
  CHECK(q6.StateAt(q6.evs.size() - 1) == a2a::TaskState::Failed);
  runner->fail = true;
  Q q7;
  CHECK(!ex.Execute(ctx, req, q7) && q7.StateAt(q7.evs.size() - 1) == a2a::TaskState::Failed);
  runner->fail = false;
  // Processor (conversion) error → Failed, nil.
  auto unser = std::make_shared<adk::SessionEvent>();
  unser->Content = std::make_shared<genai::PartsContent>();
  auto fc = std::make_shared<genai::Part>();
  fc->FunctionCall = std::make_shared<genai::FunctionCallPart>();
  fc->FunctionCall->Args.set("x", jsonschema::Value(std::numeric_limits<double>::quiet_NaN()));
  unser->Content->Parts = {fc};
  runner->script = {{unser, std::nullopt}};
  Q q8;
  CHECK(!ex.Execute(ctx, req, q8) && q8.StateAt(q8.evs.size() - 1) == a2a::TaskState::Failed);
  // Write failure is returned.
  runner->script = {{Text("a"), std::nullopt}};
  Q q9;
  q9.failAt = 1;
  CHECK(ex.Execute(ctx, req, q9)->msg == "queue closed");
  // prepareSession: Create failure.
  sessions->exists = false;
  sessions->createFails = true;
  Q q10;
  auto pe = ex.Execute(ctx, req, q10);
  CHECK(pe && pe->msg == "failed to create a session: db down");
  // Cancel.
  RequestContext none;
  Q qc;
  CHECK(ex.Cancel(ctx, none, qc)->msg == "no task provided" && qc.evs.empty());
  CHECK(!ex.Cancel(ctx, req, qc) && qc.evs.size() == 1 && qc.StateAt(0) == a2a::TaskState::Canceled);
  // Implements AgentExecutor.
  AgentExecutor* asIface = &ex;
  CHECK(asIface != nullptr);
  CHECK_EXIT("adk_adka_executor_test");
}

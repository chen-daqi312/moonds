// unit u468a200690, module CallbackContext (agent/callback_context.go).
// One CHECK group per sentence of the module's semantics.
#include <any>
#include <memory>
#include <string>

#include "check.h"
#include "moonds/adk/agentctx/callback_context.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::agentctx;

namespace {
struct Named : Agent {
  std::string Name() const override { return "helper"; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context&, adk::InvocationContext*) override { return Result<EventStream>::Fail(GoError{"x"}); }
};
// Artifacts whose saves fail for one name.
struct Flaky : InMemoryArtifacts {
  Result<std::int64_t> Save(const std::string& name, std::string data) override {
    if (name == "bad") return Result<std::int64_t>::Fail(GoError{"disk full"});
    return InMemoryArtifacts::Save(name, std::move(data));
  }
};
std::string S(const Result<std::any>& r) { return std::any_cast<std::string>(r.value()); }
}  // namespace

int main() {
  Named agent;
  auto session = std::make_shared<SessionView>();
  session->ID = "s1";
  session->AppName = "app";
  session->UserID = "u1";
  session->State->Set("k", std::string("session"));
  session->State->Set("only_session", std::string("v0"));
  auto arts = std::make_shared<Flaky>();
  InvocationCtx::Config cfg;
  cfg.Agent = &agent;
  cfg.Artifacts = arts;
  cfg.Session = session;
  cfg.InvocationID = "e-9";
  cfg.Branch = "root.helper";
  cfg.UserContent = std::make_shared<genai::Content>(genai::Content{"user", {"hello"}});
  auto ic = InvocationCtx::New(cfg);

  // Both constructors: nil actions become an empty {StateDelta, ArtifactDelta}.
  auto plain = CallbackContext::New(ic);
  auto tracked = CallbackContext::NewWithArtifactTracking(ic);
  CHECK(plain->Actions() && plain->Actions()->StateDelta.empty() && plain->Actions()->ArtifactDelta.empty());
  CHECK(tracked->Actions() && tracked->Actions()->StateDelta.empty() && tracked->Actions()->ArtifactDelta.empty());
  // Given actions are stored as they are.
  auto mine = std::make_shared<EventActions>();
  CHECK(CallbackContext::New(ic, mine)->Actions() == mine.get());

  // AgentName delegates to invocationContext.Agent().Name().
  CHECK(plain->AgentName() == "helper");
  // InvocationID/UserContent/AppName/Branch/SessionID/UserID delegate.
  CHECK(plain->InvocationID() == "e-9" && plain->UserContent() == cfg.UserContent);
  CHECK(plain->AppName() == "app" && plain->Branch() == "root.helper");
  CHECK(plain->SessionID() == "s1" && plain->UserID() == "u1");
  // ReadonlyState delegates to the session's state.
  CHECK(plain->ReadonlyState() == session->State.get());

  // State().Get checks StateDelta first, then falls through to the session.
  plain->Actions()->StateDelta["k"] = std::string("delta");
  CHECK(S(plain->State()->Get("k")) == "delta");
  CHECK(S(plain->State()->Get("only_session")) == "v0");
  CHECK(!plain->State()->Get("missing").ok());
  // State().Set writes to both StateDelta and the session state.
  CHECK(!plain->State()->Set("new", std::string("x")));
  CHECK(std::any_cast<std::string>(plain->Actions()->StateDelta.at("new")) == "x");
  CHECK(S(session->State->Get("new")) == "x");
  CHECK(S(plain->State()->Get("new")) == "x");
  // Set for one key keeps the delta entries of other keys.
  CHECK(std::any_cast<std::string>(plain->Actions()->StateDelta.at("k")) == "delta");
  // State().All delegates to the session state (no delta overlay).
  bool sawSessionK = false;
  for (auto& kv : plain->State()->All())
    if (kv.first == "k") sawSessionK = std::any_cast<std::string>(kv.second) == "session";
  CHECK(sawSessionK);

  // Artifacts(): the plain accessor is the invocation's.
  CHECK(plain->Artifacts() == arts.get());
  CHECK(plain->Artifacts()->Save("a", "1").value() == 0);
  CHECK(plain->Actions()->ArtifactDelta.empty());
  // Tracked Save records the version in ArtifactDelta on success.
  CHECK(tracked->Artifacts() != arts.get());
  CHECK(tracked->Artifacts()->Save("a", "2").value() == 1);
  CHECK(tracked->Actions()->ArtifactDelta.at("a") == 1);
  // A later save of the same name: last write wins.
  CHECK(tracked->Artifacts()->Save("a", "3").value() == 2);
  CHECK(tracked->Actions()->ArtifactDelta.at("a") == 2 && tracked->Actions()->ArtifactDelta.size() == 1);
  // A failed save leaves ArtifactDelta untouched.
  CHECK(!tracked->Artifacts()->Save("bad", "x").ok());
  CHECK(tracked->Actions()->ArtifactDelta.count("bad") == 0);
  // With nil actions the delta starts empty and receives the first save.
  auto fresh = CallbackContext::NewWithArtifactTracking(ic, nullptr);
  CHECK(fresh->Artifacts()->Save("b", "x").ok());
  CHECK(fresh->Actions()->ArtifactDelta.size() == 1 && fresh->Actions()->ArtifactDelta.at("b") == 0);
  // Loads pass through the tracked accessor.
  CHECK(tracked->Artifacts()->Load("a").value() == "3");
  CHECK_EXIT("callback_context");
}

#include <string>
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/runner/runner.h"
#include "check.h"
using namespace moonds::adk;
using namespace moonds::adk::runner;

struct NopAgent : Agent {
  std::string Name() const override { return "nop"; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStream{}); }
};

struct FailingService : SessionService {
  using S = Result<std::shared_ptr<Session>>;
  S Create(Context&, const SessionCreateRequest&) override { return S::Fail(moonds::GoError{"quota exceeded"}); }
  S Get(Context&, const SessionGetRequest&) override { return S::Fail(moonds::GoError{"n/a"}); }
  Result<std::vector<std::shared_ptr<Session>>> List(Context&, const SessionListRequest&) override {
    return Result<std::vector<std::shared_ptr<Session>>>::Ok({});
  }
  Err Delete(Context&, const SessionDeleteRequest&) override { return std::nullopt; }
  Err AppendEvent(Context&, const SessionAppendEventRequest&) override { return std::nullopt; }
};

int main() {
  Context ctx;
  NopAgent ag;
  CounterUuidSource sids;
  InMemorySessionService mem(sids);
  Runner r{"app", &ag, &mem};
  // Run panics for every input.
  CHECK_PANICS(r.Run(ctx, "u", "s", nullptr, nullptr), "unimplemened");
  CHECK_PANICS(r.Run(ctx, "", "", std::make_shared<moonds::genai::Content>(), std::make_shared<AgentRunConfig>()),
               "unimplemened");
  Runner empty;
  CHECK_PANICS(empty.Run(ctx, "u", "s", nullptr, nullptr), "unimplemened");
  // Config compatibility.
  AgentRunConfig cfc;
  cfc.SupportCFC = true;
  CHECK(IsCompatible(cfc, AgentKind::kLlm) && !IsCompatible(cfc, AgentKind::kOther));
  CHECK(IsCompatible(AgentRunConfig{}, AgentKind::kOther) && IsCompatible(AgentRunConfig{}, AgentKind::kLlm));
  // Intended flow: success.
  CounterUuidSource inv(100);
  auto msg = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"user", {"hi"}});
  auto cfg = std::make_shared<AgentRunConfig>();
  auto ok = RunIntended(r, ctx, inv, "user-1", msg, cfg);
  CHECK(ok.ok());
  auto& ic = ok.value();
  CHECK(ic.Agent == &ag && ic.SessionService == &mem && ic.UserContent == msg && ic.RunConfig == cfg);
  CHECK(ic.InvocationID.size() == 36 && ic.Session && ic.Session->AppName == "app" && ic.Session->UserID == "user-1");
  CHECK(!ic.EndInvocation);
  CHECK(mem.List(ctx, SessionListRequest{"app", "user-1"}).value().size() == 1);
  auto ok2 = RunIntended(r, ctx, inv, "user-1", msg, cfg);
  CHECK(ok2.ok() && ok2.value().InvocationID != ic.InvocationID && ok2.value().Session->ID != ic.Session->ID);
  // Intended flow: Create error returned unchanged.
  FailingService bad;
  Runner rb{"app", &ag, &bad};
  auto fail = RunIntended(rb, ctx, inv, "user-1", msg, cfg);
  CHECK(!fail.ok() && fail.error()->msg == "quota exceeded");
  // Invalid user id is a Create error too.
  auto inval = RunIntended(r, ctx, inv, "", msg, cfg);
  CHECK(!inval.ok());
  // Layering.
  CHECK(LayeringAcyclic());
  CHECK(Imports(Pkg::kRunner, Pkg::kAdk) && Imports(Pkg::kRunner, Pkg::kAgent) && Imports(Pkg::kAgent, Pkg::kAdk));
  CHECK(!Imports(Pkg::kAdk, Pkg::kAgent) && !Imports(Pkg::kAdk, Pkg::kRunner) && !Imports(Pkg::kAgent, Pkg::kRunner));
  CHECK(Reaches(Pkg::kRunner, Pkg::kAdk) && !Reaches(Pkg::kAdk, Pkg::kAdk) && !Reaches(Pkg::kRunner, Pkg::kRunner));
  CHECK_EXIT("adk_runner_test");
}

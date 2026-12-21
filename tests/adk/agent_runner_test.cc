// Unit ub30ffd1448, module AgentRunner (internal/runner/runner.go): one group
// per sentence of the module's "Source semantics".
#include <string>
#include "check.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/runner/runner.h"
using namespace moonds::adk;
using namespace moonds::adk::runner;

struct EchoAgent : Agent {
  int runs = 0;
  std::string Name() const override { return "echo"; }
  std::string Description() const override { return "echoes"; }
  Result<EventStream> Run(Context&, InvocationContext* ic) override {
    ++runs;
    auto e = NewEvent(ic->InvocationID);
    e->Author = Name();
    e->Branch = ic->Branch;
    return Result<EventStream>::Ok(EventStreamOf({{e, std::nullopt}}));
  }
};

int main() {
  Context ctx{false};
  CounterUuidSource ids;
  InMemorySessionService mem(ids);
  EchoAgent agent;
  // 1. Runner holds AppName, the root Agent and the SessionService.
  Runner r{"weather", &agent, &mem};
  CHECK(r.AppName == "weather" && r.Agent == &agent && r.SessionService == &mem);
  // 2. Run panics "unimplemened" (sic) for every input; nothing is created.
  {
    auto msg = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"user", {"hi"}});
    auto cfg = std::make_shared<AgentRunConfig>();
    CHECK_PANICS(r.Run(ctx, "u", "s", msg, cfg), "unimplemened");
    cfg->SupportCFC = true;
    CHECK_PANICS(r.Run(ctx, "", "", nullptr, cfg), "unimplemened");
    CHECK_PANICS(r.Run(ctx, "u", "s", nullptr, nullptr), "unimplemened");
    Runner empty;
    CHECK_PANICS(empty.Run(ctx, "u", "s", msg, cfg), "unimplemened");
    CHECK(mem.List(ctx, {"weather", "u"}).value().empty() && agent.runs == 0);
  }
  // 3. TODO contract: SupportCFC requires an LLM agent.
  {
    AgentRunConfig on, off;
    on.SupportCFC = true;
    CHECK(!IsCompatible(on, AgentKind::kOther) && IsCompatible(on, AgentKind::kLlm));
    CHECK(IsCompatible(off, AgentKind::kOther) && IsCompatible(off, AgentKind::kLlm));
  }
  // 4. Planned flow: Create for (AppName, userID); error returned unchanged;
  //    otherwise build the invocation context and run.
  {
    auto msg = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"user", {"rain?"}});
    auto cfg = std::make_shared<AgentRunConfig>();
    InvocationContext ic;
    auto out = RunPlanned(r, ctx, ids, "alice", msg, cfg, &ic);
    CHECK(out.ok() && agent.runs == 1);
    auto sessions = mem.List(ctx, {"weather", "alice"}).value();
    CHECK(sessions.size() == 1 && ic.Session == sessions[0]);
    CHECK(ic.InvocationID.rfind("e-", 0) == 0 && ic.Agent == &agent && ic.SessionService == &mem);
    CHECK(ic.UserContent == msg && ic.RunConfig == cfg && ic.Branch == "echo");
    auto evs = Drain(out.value()).first;
    CHECK(evs.size() == 1 && evs[0]->InvocationID == ic.InvocationID && evs[0]->Author == "echo");
    auto bad = RunPlanned(Runner{"", &agent, &mem}, ctx, ids, "alice", msg, cfg);
    auto direct = mem.Create(ctx, {"", "alice", "", std::nullopt});
    CHECK(!bad.ok() && bad.error() == direct.error() && agent.runs == 1);
    Context dead{true};
    auto cancelled = RunPlanned(r, dead, ids, "bob", msg, cfg);
    CHECK(!cancelled.ok() && cancelled.error() == MakeErr("context canceled") && agent.runs == 1);
    auto intended = RunIntended(r, ctx, ids, "carol", msg, cfg);
    CHECK(intended.ok() && intended.value().Session->UserID == "carol");
  }
  CHECK_EXIT("adk_agent_runner_test");
}

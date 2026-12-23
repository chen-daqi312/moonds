// Unit uc77548bb9c, module RunnerEntry (internal/runner/runner.go): Run is a
// stub that panics for every input and leaves the session store untouched;
// the commented plan creates a session (its error returned as is) and builds
// the invocation context from session, message and config.
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/adk/runner/runner.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
struct Plain : TreeAgent {
  Plain() : TreeAgent("plain", "") {}
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStream{}); }
};
// A store that counts calls and can fail Create.
struct CountingStore : SessionService {
  int creates = 0, others = 0;
  bool fail = false;
  Result<std::shared_ptr<Session>> Create(Context&, const SessionCreateRequest& r) override {
    ++creates;
    if (fail) return Result<std::shared_ptr<Session>>::Fail(GoError{"create failed"});
    return Result<std::shared_ptr<Session>>::Ok(std::make_shared<Session>("s1", r.AppName, r.UserID, this));
  }
  Result<std::shared_ptr<Session>> Get(Context&, const SessionGetRequest&) override {
    ++others;
    return Result<std::shared_ptr<Session>>::Fail(GoError{"x"});
  }
  Result<std::vector<std::shared_ptr<Session>>> List(Context&, const SessionListRequest&) override {
    ++others;
    return Result<std::vector<std::shared_ptr<Session>>>::Ok({});
  }
  Err Delete(Context&, const SessionDeleteRequest&) override {
    ++others;
    return std::nullopt;
  }
  Err AppendEvent(Context&, const SessionAppendEventRequest&) override {
    ++others;
    return std::nullopt;
  }
};
}  // namespace

int main() {
  Plain plain;
  CountingStore store;
  Runner r{"app", &plain, &store};
  CHECK(r.AppName == "app" && r.Agent == &plain && r.SessionService == &store);

  // Run panics with "unimplemened" for every input, touching nothing.
  auto cfc = std::make_shared<AgentRunConfig>();
  cfc->SupportCFC = true;  // incompatible with a non-LLM agent, still not validated
  auto msg = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  for (auto cfg : {std::shared_ptr<AgentRunConfig>(), std::make_shared<AgentRunConfig>(), cfc}) {
    Context ctx;
    CHECK_PANICS(r.Run(ctx, "u", "s", msg, cfg), "unimplemened");
    CHECK_PANICS(r.Run(ctx, "", "", nullptr, cfg), "unimplemened");
  }
  CHECK(store.creates == 0 && store.others == 0);

  // cfg/agent compatibility: support_cfc requires an LLM agent.
  CHECK(IsCompatible(AgentRunConfig{}, AgentKind::kOther) && IsCompatible(*cfc, AgentKind::kLlm));
  CHECK(!IsCompatible(*cfc, AgentKind::kOther));

  // The planned flow: a Create error is returned unchanged.
  {
    Context ctx;
    CounterUuidSource ids;
    store.fail = true;
    auto out = RunIntended(r, ctx, ids, "u", msg, cfc);
    CHECK(!out.ok() && out.error()->msg == "create failed" && store.creates == 1);
    store.fail = false;
    auto ok = RunIntended(r, ctx, ids, "u", msg, cfc);
    CHECK(ok.ok() && store.creates == 2);
    const auto& ic = ok.value();
    CHECK(ic.Session && ic.Session->AppName == "app" && ic.Session->UserID == "u");
    CHECK(ic.UserContent == msg && ic.RunConfig == cfc && ic.Agent == &plain && ic.SessionService == &store);
    CHECK(!ic.InvocationID.empty());
  }
  CHECK_EXIT("adk_runner_entry_test");
}

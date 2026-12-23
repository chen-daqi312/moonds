// unit u468a200690, module ToolContextWrapper (agent/tool_context_wrapper.go).
// One CHECK group per sentence of the module's semantics.
#include <string>

#include "agentctx_fixture.h"
#include "check.h"
#include "moonds/adk/agentctx/callback_context_wrapper.h"
#include "moonds/adk/agentctx/tool_context_wrapper.h"

using namespace fixture;

int main() {
  World w;
  auto tc = ToolContextWrapper::Wrap(w.node);
  auto M = [](const char* m) { return ToolContextWrapper::Message(m); };
  auto base = Ctx::Background();

  // Unsupported: WithAgentTimeout → (nil, nil); InvocationContext,
  // SubScheduler, Agent → nil; EndInvocation no-op; WithBranch, WithContext,
  // WithAgentContext → nil. Each logs "<M>() is not supported for tool context".
  auto [at, atc] = tc->WithAgentTimeout(std::chrono::seconds(1));
  CHECK(!at && !atc && w.LoggedOnce(M("WithAgentTimeout")));
  CHECK(tc->InvocationContext() == nullptr && w.LoggedOnce(M("InvocationContext")));
  CHECK(tc->SubScheduler() == nullptr && w.LoggedOnce(M("SubScheduler")));
  CHECK(tc->Agent() == nullptr && w.LoggedOnce(M("Agent")));
  tc->EndInvocation();
  CHECK(!w.ic->Ended() && w.LoggedOnce(M("EndInvocation")));
  CHECK(tc->WithBranch("x") == nullptr && w.LoggedOnce(M("WithBranch")));
  CHECK(tc->WithContext(base) == nullptr && w.LoggedOnce(M("WithContext")));
  CHECK(tc->WithAgentContext(base) == nullptr && w.LoggedOnce(M("WithAgentContext")));
  // The embedded context does support them.
  CHECK(w.node->WithBranch("x") != nullptr && w.node->InvocationContext() != nullptr);

  // WithAgentCancel IS supported for a tool context (it delegates)...
  auto [ac, acancel] = tc->WithAgentCancel();
  CHECK(ac && acancel && w.logs.empty());
  acancel();
  CHECK(ac->Done() && !tc->Done());
  // ...SearchMemory too...
  auto sm = tc->SearchMemory("q");
  CHECK(sm.ok() && sm.value()[0] == "hit:q");
  // ...and ToolConfirmation.
  CHECK(tc->ToolConfirmation() == w.confirmation.get() && tc->ToolConfirmation()->Confirmed);
  // The callback wrapper refuses all three.
  auto cb = CallbackContextWrapper::Wrap(w.node);
  CHECK(cb->WithAgentCancel().first == nullptr && !cb->SearchMemory("q").ok() && cb->ToolConfirmation() == nullptr);
  w.logs.clear();

  // Delegated tool-call methods: Actions, FunctionCallID,
  // RequestConfirmation, OutputForAncestors.
  CHECK(tc->Actions() == w.actions.get());
  CHECK(tc->FunctionCallID() == "call-1");
  CHECK(!tc->RequestConfirmation("ok?", std::string("p")));
  CHECK(w.ic->Paused("call-1"));
  CHECK((tc->OutputForAncestors() == std::vector<std::string>{"/root"}));
  // Delegated deltas: WithDelta / WithICDelta.
  CommonContextDelta d;
  d.InvocationContextDelta = InvocationContextDelta{};
  d.InvocationContextDelta->Branch = std::string("root.t");
  CHECK(tc->WithDelta(&d)->Branch() == "root.t");
  CHECK(tc->WithICDelta(&*d.InvocationContextDelta)->Branch() == "root.t");
  // Delegated common methods.
  CHECK(tc->AgentName() == "worker" && tc->AppName() == "app" && tc->Artifacts() == w.arts.get());
  CHECK(tc->Branch() == "root.worker" && tc->InvocationID() == "e-7" && tc->SessionID() == "s1");
  CHECK(tc->ReadonlyState() == w.session->State.get() && tc->State() == w.session->State.get());
  CHECK(tc->UserContent() == w.node->UserContent() && tc->UserID() == "u1");
  CHECK(!tc->Deadline() && !tc->Done() && !tc->Err());
  CHECK(std::any_cast<std::string>(tc->Value(Key{1})) == "v");
  CHECK(w.logs.empty());

  // Value: nil wrapper / nil context → nil; valid → delegates.
  CHECK(!ValueOf(nullptr, std::any(Key{1})).has_value());
  ToolContextWrapper empty(nullptr);
  CHECK(!empty.Value(Key{1}).has_value());
  CHECK(ValueOf(tc.get(), std::any(Key{1})).has_value());

  // It is an agent.Context.
  AgentContext* asCtx = tc.get();
  CHECK(asCtx->FunctionCallID() == "call-1");
  CHECK_EXIT("tool_context_wrapper");
}

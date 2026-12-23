// unit u468a200690, module CallbackContextWrapper
// (agent/callback_context_wrapper.go). One CHECK group per sentence.
#include <string>

#include "agentctx_fixture.h"
#include "check.h"
#include "moonds/adk/adkcontext.h"
#include "moonds/adk/agentctx/callback_context_wrapper.h"

using namespace fixture;

int main() {
  World w;
  auto cb = CallbackContextWrapper::Wrap(w.node);
  auto M = [](const char* m) { return CallbackContextWrapper::Message(m); };

  // Unsupported: log "<M>() is not supported for callback context" and
  // return nil/zero — even though the embedded context has a value.
  auto [ac, acancel] = cb->WithAgentCancel();
  CHECK(!ac && !acancel && w.LoggedOnce(M("WithAgentCancel")));
  auto [at, atcancel] = cb->WithAgentTimeout(std::chrono::seconds(1));
  CHECK(!at && !atcancel && w.LoggedOnce(M("WithAgentTimeout")));
  CHECK(cb->InvocationContext() == nullptr && w.node->InvocationContext() != nullptr);
  CHECK(w.LoggedOnce(M("InvocationContext")));
  CHECK(cb->SubScheduler() == nullptr && w.node->SubScheduler() != nullptr && w.LoggedOnce(M("SubScheduler")));
  CHECK(cb->Agent() == nullptr && w.node->Agent() != nullptr && w.LoggedOnce(M("Agent")));
  // EndInvocation is a no-op.
  cb->EndInvocation();
  CHECK(!w.ic->Ended() && w.LoggedOnce(M("EndInvocation")));
  // SearchMemory returns nil and an explicit error.
  auto sm = cb->SearchMemory("q");
  CHECK(!sm.ok() && sm.error()->msg == "SearchMemory() is not supported for callback context");
  CHECK(w.node->SearchMemory("q").ok());
  CHECK(cb->ToolConfirmation() == nullptr && w.node->ToolConfirmation() != nullptr);
  CHECK(w.LoggedOnce(M("ToolConfirmation")));
  CHECK(cb->OutputForAncestors().empty() && !w.node->OutputForAncestors().empty());
  CHECK(w.LoggedOnce(M("OutputForAncestors")));

  // Delegated: AgentName AppName Artifacts Branch InvocationID ReadonlyState
  // SessionID State UserContent UserID Value Deadline Done Err.
  CHECK(cb->AgentName() == "worker" && cb->AppName() == "app" && cb->Artifacts() == w.arts.get());
  CHECK(cb->Branch() == "root.worker" && cb->InvocationID() == "e-7");
  CHECK(cb->ReadonlyState() == w.session->State.get() && cb->State() == w.session->State.get());
  CHECK(cb->SessionID() == "s1" && cb->UserID() == "u1" && cb->UserContent() == w.node->UserContent());
  CHECK(std::any_cast<std::string>(cb->Value(Key{1})) == "v");
  CHECK(!cb->Deadline().has_value() && !cb->Done() && !cb->Err());
  CHECK(w.logs.empty());  // delegation logs nothing
  // The embedded node's identity answer is inherited through the wrapper.
  CHECK(adkcontext::FromContext(nullptr).IsZero());
  auto id = std::any_cast<adkcontext::Identity>(cb->Value(adkcontext::IdentityKey));
  CHECK(id.InvocationID == "e-7" && id.AgentName == "worker" && id.SessionID == "s1");

  // WithDelta and WithICDelta are forwarded (not unsupported): the embedded
  // context's result is returned.
  CommonContextDelta d;
  d.InvocationContextDelta = InvocationContextDelta{};
  d.InvocationContextDelta->Branch = std::string("root.other");
  auto wd = cb->WithDelta(&d);
  CHECK(wd && wd->Branch() == "root.other" && w.logs.empty());
  auto wi = cb->WithICDelta(&*d.InvocationContextDelta);
  CHECK(wi && wi->Branch() == "root.other" && w.logs.empty());

  // Value: nil wrapper or nil embedded context → nil, no dereference.
  CHECK(!ValueOf(nullptr, std::any(Key{1})).has_value());
  CallbackContextWrapper empty(nullptr);
  CHECK(!empty.Value(Key{1}).has_value());
  // With a valid context Value delegates.
  CHECK(ValueOf(cb.get(), std::any(Key{1})).has_value());

  // It is an agent.Context.
  AgentContext* asCtx = cb.get();
  CHECK(asCtx->AgentName() == "worker");
  CHECK_EXIT("callback_context_wrapper");
}

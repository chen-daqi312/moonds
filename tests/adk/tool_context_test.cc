// unit u468a200690, module ToolContext (tool.go): the ToolContext of a tool
// call and the Tool interface whose ProcessRequest prepares the outgoing LLM
// request. One CHECK group per sentence of the module's semantics.
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/adk/tool_process.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
// A tool that declares itself in the request.
struct Declaring : Tool {
  std::string n, d;
  int* calls;
  Declaring(std::string a, std::string b, int* c) : n(std::move(a)), d(std::move(b)), calls(c) {}
  std::string Name() const override { return n; }
  std::string Description() const override { return d; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest* req) override {
    ++*calls;
    DeclareTool(req, n);
    return std::nullopt;
  }
};
// A tool whose preprocessing fails.
struct Failing : Tool {
  std::string Name() const override { return "bad"; }
  std::string Description() const override { return ""; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest*) override { return GoError{"bad schema"}; }
};
// A preprocessing tool that reads what earlier tools produced.
struct Counter : Tool {
  std::size_t seen = 0;
  std::string Name() const override { return "counter"; }
  std::string Description() const override { return ""; }
  Err ProcessRequest(Context&, ToolContext* tc, LLMRequest* req) override {
    seen = req->GenerateConfig ? req->GenerateConfig->tools.size() : 0;
    // Each tool gets a fresh context: no call id, no actions yet.
    return tc->FunctionCallID.empty() && tc->EventActions.empty() ? std::nullopt : Err(GoError{"dirty"});
  }
};
}  // namespace

int main() {
  // FunctionCallID: the LLM's id is kept; a missing (empty) id is assigned.
  std::vector<genai::FunctionCall> calls{{"llm-1", "f"}, {"", "g"}, {"", "h"}};
  auto ids = AssignFunctionCallIDs(calls, [](std::size_t i) { return "adk-" + std::to_string(i); });
  CHECK(ids[0].id == "llm-1" && ids[1].id == "adk-1" && ids[2].id == "adk-2");
  CHECK(ids[1].name == "g");
  // The id maps the function response back to its call (ids distinct).
  CHECK(UniqueCallIDs(ids));
  auto back = ResolveCall(ids, RespondTo(ids[2], "ok"));
  CHECK(back && back->name == "h");
  CHECK(!ResolveCall(ids, genai::FunctionResponse{"nope", "x", ""}));

  // EventActions collects the actions of this call, in order, keeping ids.
  InvocationContext ic;
  ic.InvocationID = "e-1";
  ToolContext tc = ToolContext::ForCall(&ic, "adk-1");
  EventAction a1;
  a1.SkipSummarization = true;
  EventAction a2;
  a2.TransferToAgent = "billing";
  tc.Record(a1);
  tc.Record(a2);
  CHECK(tc.EventActions.size() == 2 && tc.EventActions[0].SkipSummarization &&
        tc.EventActions[1].TransferToAgent == "billing");
  CHECK(tc.FunctionCallID == "adk-1" && tc.InvocationContext == &ic);

  Context ctx{};
  int c1 = 0, c2 = 0;
  auto t1 = std::make_shared<Declaring>("search", "web search", &c1);
  auto t2 = std::make_shared<Declaring>("calc", "calculator", &c2);
  // Name() and Description() return the declared values.
  CHECK(t1->Name() == "search" && t1->Description() == "web search");

  // With no tools the request is sent unchanged.
  LLMRequest none;
  CHECK(!ProcessToolRequests(ctx, &ic, {}, &none) && !none.GenerateConfig);

  // A declaring tool adds itself to the request; earlier tools stay.
  LLMRequest req;
  DeclareTool(&req, "preexisting");
  auto counter = std::make_shared<Counter>();
  CHECK(!ProcessToolRequests(ctx, &ic, {t1, nullptr, t2, counter}, &req));
  CHECK((req.GenerateConfig->tools == std::vector<std::string>{"preexisting", "search", "calc"}));
  // Each tool receives the request the previous ones produced.
  CHECK(counter->seen == 3);

  // An error from ProcessRequest aborts the preparation: it is returned and
  // later tools do not run.
  LLMRequest req2;
  c2 = 0;
  Err e = ProcessToolRequests(ctx, &ic, {t1, std::make_shared<Failing>(), t2}, &req2);
  CHECK(e && e->msg == "bad schema");
  CHECK(c2 == 0);

  // LLMAgent builds its request through the same chain.
  LLMAgentConfig cfg;
  cfg.Name = "agent";
  cfg.Tools = {t1, std::make_shared<Failing>()};
  auto agent = LLMAgent::New(cfg);
  auto built = agent->BuildRequest(ctx, &ic);
  CHECK(!built.ok() && built.error()->msg == "bad schema");
  cfg.Tools = {t1, t2};
  auto ok = LLMAgent::New(cfg)->BuildRequest(ctx, &ic);
  CHECK(ok.ok() && (ok.value()->GenerateConfig->tools == std::vector<std::string>{"search", "calc"}));
  CHECK_EXIT("tool_context");
}

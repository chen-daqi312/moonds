// Unit ub30ffd1448, module ToolInvocation (tool.go): one group per sentence
// of the module's "Source semantics".
#include <string>
#include "check.h"
#include "moonds/adk/agent.h"
#include "moonds/adk/tool_request.h"
using namespace moonds::adk;
using moonds::genai::FunctionCall;

struct DeclaringTool : Tool {
  std::string name;
  explicit DeclaringTool(std::string n) : name(std::move(n)) {}
  std::string Name() const override { return name; }
  std::string Description() const override { return "declares itself"; }
  Err ProcessRequest(Context&, ToolContext* tc, LLMRequest* req) override { return DeclareTool(name, tc, req); }
};
struct FailingTool : Tool {
  std::string Name() const override { return "broken"; }
  std::string Description() const override { return "always fails"; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest* req) override {
    req->GenerateConfig->system_instruction = "scribbled";  // modifies, then fails
    return MakeErr("schema invalid");
  }
};

int main() {
  Context ctx{false};
  // 1. A ToolContext belongs to one invocation and one function call.
  {
    InvocationContext ic;
    ic.InvocationID = "e-1";
    auto tc = ToolContext::ForCall(&ic, "call-7");
    CHECK(tc.InvocationContext == &ic && tc.FunctionCallID == "call-7" && tc.EventActions.empty());
    EventAction a;
    a.SkipSummarization = true;
    tc.Record(a);
    EventAction b;
    b.TransferToAgent = "billing";
    tc.Record(b);
    CHECK(tc.EventActions.size() == 2 && tc.EventActions[0].SkipSummarization && tc.EventActions[1].TransferToAgent == "billing");
    CHECK(tc.InvocationContext == &ic && tc.FunctionCallID == "call-7");
  }
  // 2. FunctionCallID: LLM-supplied ids kept, missing ones assigned; ids map
  //    responses back to their calls; uniqueness matters.
  {
    auto gen = [](std::size_t i) { return "adk-" + std::to_string(i); };
    std::vector<FunctionCall> calls{{"llm-a", "search"}, {"", "fetch"}, {"", "sum"}};
    auto out = AssignFunctionCallIDs(calls, gen);
    CHECK(out.size() == 3 && out[0].id == "llm-a" && out[1].id == "adk-1" && out[2].id == "adk-2");
    for (std::size_t i = 0; i < 3; ++i) CHECK(out[i].name == calls[i].name && !out[i].id.empty());
    CHECK(UniqueCallIDs(out));
    auto r = RespondTo(out[1], "42");
    CHECK(r.id == "adk-1" && r.name == "fetch");
    auto back = ResolveCall(out, r);
    CHECK(back && back->name == "fetch");
    CHECK(!ResolveCall(out, moonds::genai::FunctionResponse{"nope", "x", ""}));
    std::vector<FunctionCall> dup{{"same", "a"}, {"same", "b"}};
    CHECK(!UniqueCallIDs(dup));
    CHECK(ResolveCall(dup, RespondTo(dup[1], ""))->name == "a");  // shadowed
  }
  // 3. ProcessRequest transforms the request or fails, leaving it unchanged.
  {
    DeclaringTool search("search"), fetch("fetch");
    FailingTool broken;
    LLMRequest req;
    req.GenerateConfig = std::make_shared<moonds::genai::GenerateContentConfig>();
    req.GenerateConfig->system_instruction = "be brief";
    ToolContext tc;
    CHECK(!search.ProcessRequest(ctx, &tc, &req));
    CHECK(req.GenerateConfig->tools == (std::vector<std::string>{"search"}));
    CHECK(!search.ProcessRequest(ctx, &tc, &req));  // idempotent
    CHECK(req.GenerateConfig->tools.size() == 1 && req.GenerateConfig->system_instruction == "be brief");
    LLMRequest fresh;
    CHECK(!DeclareTool("x", &tc, &fresh) && fresh.GenerateConfig && fresh.GenerateConfig->tools.size() == 1);
    CHECK(!ProcessRequestAll(ctx, {&fetch}, &tc, &req));
    CHECK(req.GenerateConfig->tools == (std::vector<std::string>{"search", "fetch"}));
    auto cfgBefore = req.GenerateConfig;
    DeclaringTool late("late");
    CHECK(ProcessRequestAll(ctx, {&late, &broken, &search}, &tc, &req) == MakeErr("schema invalid"));
    CHECK(req.GenerateConfig == cfgBefore && req.GenerateConfig->tools.size() == 2);
    CHECK(req.GenerateConfig->system_instruction == "be brief");
    CHECK(!ProcessRequestAll(ctx, {}, &tc, &req) && req.GenerateConfig->tools.size() == 2);
  }
  CHECK_EXIT("adk_tool_invocation_test");
}

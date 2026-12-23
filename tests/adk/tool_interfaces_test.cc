// unit u468a200690, module ToolInterfaces (internal/toolinternal/tool.go +
// internal/workflowinternal/finish_task_tool.go). One CHECK group per
// sentence of the module's semantics.
#include <memory>
#include <string>
#include <vector>

#include "agentctx_fixture.h"
#include "check.h"
#include "moonds/adk/toolinternal.h"

using namespace fixture;
using namespace moonds::adk::toolinternal;

namespace {
struct Echo : FunctionTool {
  std::string Name() const override { return "echo"; }
  std::string Description() const override { return "echoes"; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest*) override { return std::nullopt; }
  std::shared_ptr<genai::FunctionDeclaration> Declaration() const override {
    return std::make_shared<genai::FunctionDeclaration>(genai::FunctionDeclaration{"echo", "echoes", nullptr});
  }
  Result<Args> Run(AgentContext& ctx, const Args& args) override {
    Args out = args;
    out["call"] = ctx.FunctionCallID();
    return Result<Args>::Ok(out);
  }
};
struct Ticker : StreamingFunctionTool {
  std::string Name() const override { return "ticker"; }
  std::string Description() const override { return ""; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest*) override { return std::nullopt; }
  std::shared_ptr<genai::FunctionDeclaration> Declaration() const override { return nullptr; }
  iter::Seq2<std::string, Err> RunStream(AgentContext&, const Args&) override {
    return iter::FromPairs<std::string, Err>({{"1", std::nullopt}, {"2", std::nullopt}, {"", GoError{"stop"}}});
  }
};
struct Proc : RequestProcessor {
  Err ProcessRequest(AgentContext& ctx, LLMRequest* req) override {
    DeclareTool(req, "proc:" + ctx.AgentName());
    return std::nullopt;
  }
};
// TaskAgentTool-like: defers its response and displays its result.
struct TaskLike : Echo, ResponseDeferrer, SkipSummarizationResultDisplayer {
  bool defers, display;
  TaskLike(bool d, bool s) : defers(d), display(s) {}
  bool DefersResponse() const override { return defers; }
  bool DisplayResultOnSkipSummarization() const override { return display; }
};
std::shared_ptr<genai::Schema> Sch(const std::string& t) {
  auto s = std::make_shared<genai::Schema>();
  s->Type = t;
  return s;
}
}  // namespace

int main() {
  World w;
  // FunctionTool: Declaration() and Run(ctx, args) → (map, error).
  Echo echo;
  CHECK(echo.Declaration()->Name == "echo");
  auto r = echo.Run(*w.node, Args{{"x", 1}});
  CHECK(r.ok() && std::any_cast<int>(r.value().at("x")) == 1 &&
        std::any_cast<std::string>(r.value().at("call")) == "call-1");
  // StreamingFunctionTool.RunStream yields (string, error) pairs.
  Ticker ticker;
  std::vector<std::string> got;
  Err last;
  ticker.RunStream(*w.node, {})([&](std::string s, Err e) {
    if (e) {
      last = e;
      return false;
    }
    got.push_back(s);
    return true;
  });
  CHECK((got == std::vector<std::string>{"1", "2"}) && last && last->msg == "stop");
  // RequestProcessor: ProcessRequest(ctx, req) error.
  Proc proc;
  LLMRequest req;
  CHECK(!proc.ProcessRequest(*w.node, &req) && req.GenerateConfig->tools[0] == "proc:worker");

  // ResponseDeferrer: true skips function-response generation (TaskAgentTool);
  // false — or a tool without the interface — gets the normal FR.
  CHECK(!GeneratesFunctionResponse(TaskLike(true, false)));
  CHECK(GeneratesFunctionResponse(TaskLike(false, false)));
  CHECK(GeneratesFunctionResponse(echo));
  // SkipSummarizationResultDisplayer: true surfaces the result as text;
  // false (or absent) suppresses it.
  CHECK(TextOnSkipSummarization(TaskLike(false, true), "answer") == std::optional<std::string>("answer"));
  CHECK(!TextOnSkipSummarization(TaskLike(false, false), "ack"));
  CHECK(!TextOnSkipSummarization(echo, "ack"));

  // Constants.
  CHECK(FinishTaskToolName == "finish_task" && FinishTaskSuccessResult == "Task completed." &&
        defaultWrapperKey == "result");

  // NewFinishTaskTool on a non-LLMAgent fails.
  auto bad = NewFinishTaskTool(&w.agent);
  CHECK(!bad.ok() && bad.error()->msg == "NewFinishTaskTool: \"worker\" is not an LLMAgent");

  // nil OutputSchema → {result: string} required; base description only.
  LLMAgentConfig cfg;
  cfg.Name = "task";
  auto plain = LLMAgent::New(cfg);
  auto t0 = NewFinishTaskTool(plain.get()).value();
  auto p0 = t0->Declaration()->Parameters;
  CHECK(p0->Type == "OBJECT" && p0->Properties.at("result")->Type == "STRING");
  CHECK((p0->Required == std::vector<std::string>{"result"}));
  CHECK(t0->Description() ==
        "Signal that this agent has completed its delegated task. Call this when you have finished your delegated task.");
  CHECK(t0->WrapperKey() == "result");

  // An object OutputSchema (any case) is used as is; no wrapper key.
  auto objSchema = Sch("object");
  objSchema->Properties["score"] = Sch("NUMBER");
  auto objAgent = LLMAgent::New(cfg);
  objAgent->SetOutputSchema(objSchema);
  auto t1 = NewFinishTaskTool(objAgent.get()).value();
  CHECK(t1->Declaration()->Parameters == objAgent->OutputSchema());
  CHECK(t1->WrapperKey().empty());
  // With an OutputSchema the description asks for the output data.
  CHECK(t1->Description() == finishTaskDescription + " Pass the required output data in the parameters.");

  // A non-object OutputSchema is wrapped under "result".
  auto arrAgent = LLMAgent::New(cfg);
  arrAgent->SetOutputSchema(Sch("ARRAY"));
  auto t2 = NewFinishTaskTool(arrAgent.get()).value();
  auto p2 = t2->Declaration()->Parameters;
  CHECK(p2->Type == "OBJECT" && p2->Properties.at("result") == arrAgent->OutputSchema());
  CHECK((p2->Required == std::vector<std::string>{"result"}) && t2->WrapperKey() == "result");

  // isObjectSchema: case-insensitive; nil is not an object.
  CHECK(isObjectSchema(Sch("OBJECT").get()) && isObjectSchema(Sch("Object").get()));
  CHECK(!isObjectSchema(Sch("STRING").get()) && !isObjectSchema(nullptr));

  // FinishTaskTool: Name "finish_task", not long-running, declares itself,
  // and Run reports the success result.
  CHECK(t0->Name() == "finish_task" && !t0->IsLongRunning());
  LLMRequest req2;
  Context gctx{};
  CHECK(!t0->ProcessRequest(gctx, nullptr, &req2) && req2.GenerateConfig->tools[0] == "finish_task");
  auto done = t0->Run(*w.node, {});
  CHECK(done.ok() && std::any_cast<std::string>(done.value().at("result")) == "Task completed.");
  CHECK_EXIT("tool_interfaces");
}

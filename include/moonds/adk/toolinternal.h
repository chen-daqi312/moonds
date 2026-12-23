// Port of internal/toolinternal/tool.go and
// internal/workflowinternal/finish_task_tool.go: the internal tool
// interfaces the flow checks for, and the finish_task tool a task agent
// calls to signal that its delegated task is done.
#pragma once

#include <algorithm>
#include <any>
#include <cctype>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>

#include "moonds/adk/agentctx/context.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/adk/tool.h"
#include "moonds/adk/tool_process.h"
#include "moonds/genai/schema.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace adk {
namespace toolinternal {

using Args = std::map<std::string, std::any>;

// type FunctionTool interface { tool.Tool; Declaration(); Run(ctx, args) }.
class FunctionTool : public Tool {
 public:
  virtual std::shared_ptr<genai::FunctionDeclaration> Declaration() const = 0;
  virtual Result<Args> Run(agentctx::AgentContext& ctx, const Args& args) = 0;
};

// type StreamingFunctionTool interface { tool.Tool; Declaration();
// RunStream(ctx, args) iter.Seq2[string, error] }.
class StreamingFunctionTool : public Tool {
 public:
  virtual std::shared_ptr<genai::FunctionDeclaration> Declaration() const = 0;
  virtual iter::Seq2<std::string, Err> RunStream(agentctx::AgentContext& ctx, const Args& args) = 0;
};

// type RequestProcessor interface { ProcessRequest(ctx, req) error }.
class RequestProcessor {
 public:
  virtual ~RequestProcessor() = default;
  virtual Err ProcessRequest(agentctx::AgentContext& ctx, LLMRequest* req) = 0;
};

// type ResponseDeferrer interface { DefersResponse() bool }: true skips the
// function-response generation (TaskAgentTool answers later itself).
class ResponseDeferrer {
 public:
  virtual ~ResponseDeferrer() = default;
  virtual bool DefersResponse() const = 0;
};

// type SkipSummarizationResultDisplayer interface: only tools returning true
// have their result surfaced as text when SkipSummarization ends the loop.
// (agenttool sets SkipSummarization because the sub-agent already answered;
// other tools set it to suppress an internal acknowledgement.)
class SkipSummarizationResultDisplayer {
 public:
  virtual ~SkipSummarizationResultDisplayer() = default;
  virtual bool DisplayResultOnSkipSummarization() const = 0;
};

// Whether the flow generates a function response for t's call.
inline bool GeneratesFunctionResponse(const Tool& t) {
  auto* d = dynamic_cast<const ResponseDeferrer*>(&t);
  return !(d && d->DefersResponse());
}
// The text surfaced when SkipSummarization ends the loop after t: the result
// for a displaying tool, nothing otherwise.
inline std::optional<std::string> TextOnSkipSummarization(const Tool& t, const std::string& result) {
  auto* d = dynamic_cast<const SkipSummarizationResultDisplayer*>(&t);
  if (d && d->DisplayResultOnSkipSummarization()) return result;
  return std::nullopt;
}

inline const std::string FinishTaskToolName = "finish_task";
inline const std::string FinishTaskSuccessResult = "Task completed.";
inline const std::string defaultWrapperKey = "result";
inline const std::string finishTaskDescription =
    "Signal that this agent has completed its delegated task. Call this when you have finished your delegated task.";
inline const std::string finishTaskSchemaSuffix = " Pass the required output data in the parameters.";

// isObjectSchema: the schema's type is OBJECT, case-insensitively; nil is not.
inline bool isObjectSchema(const genai::Schema* s) {
  if (!s) return false;
  std::string t = s->Type;
  std::transform(t.begin(), t.end(), t.begin(), [](unsigned char c) { return static_cast<char>(std::tolower(c)); });
  return t == "object";
}

class FinishTaskTool : public FunctionTool {
 public:
  FinishTaskTool(std::string description, std::shared_ptr<genai::Schema> wrapped, std::string wrapperKey)
      : desc_(std::move(description)), wrapped_(std::move(wrapped)), key_(std::move(wrapperKey)) {}
  std::string Name() const override { return FinishTaskToolName; }
  std::string Description() const override { return desc_; }
  bool IsLongRunning() const { return false; }
  // Declaration().Parameters is the wrapped schema.
  std::shared_ptr<genai::FunctionDeclaration> Declaration() const override {
    return std::make_shared<genai::FunctionDeclaration>(genai::FunctionDeclaration{Name(), desc_, wrapped_});
  }
  // The key the output was wrapped under; "" when the schema was an object.
  const std::string& WrapperKey() const noexcept { return key_; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest* req) override {
    DeclareTool(req, Name());
    return std::nullopt;
  }
  Result<Args> Run(agentctx::AgentContext&, const Args&) override {
    return Result<Args>::Ok(Args{{"result", FinishTaskSuccessResult}});
  }

 private:
  std::string desc_;
  std::shared_ptr<genai::Schema> wrapped_;
  std::string key_;
};

// NewFinishTaskTool(agent): agent must be an LLMAgent. Its OutputSchema
// decides the parameters: nil → {result: string} (required); an object
// schema → used as is (no wrapper key); any other schema → wrapped as
// {type: OBJECT, properties: {result: schema}, required: [result]}.
// With an OutputSchema the description asks for the output data.
inline Result<std::shared_ptr<FinishTaskTool>> NewFinishTaskTool(Agent* agent) {
  using R = Result<std::shared_ptr<FinishTaskTool>>;
  auto* llm = dynamic_cast<LLMAgent*>(agent);
  if (!llm)
    return R::Fail(GoError{"NewFinishTaskTool: \"" + (agent ? agent->Name() : std::string()) + "\" is not an LLMAgent"});
  const auto& out = llm->OutputSchema();
  std::shared_ptr<genai::Schema> wrapped;
  std::string key;
  if (!out) {
    wrapped = std::make_shared<genai::Schema>();
    wrapped->Type = "OBJECT";
    auto str = std::make_shared<genai::Schema>();
    str->Type = "STRING";
    wrapped->Properties[defaultWrapperKey] = str;
    wrapped->Required = {defaultWrapperKey};
    key = defaultWrapperKey;
  } else if (isObjectSchema(out.get())) {
    wrapped = out;
  } else {
    wrapped = std::make_shared<genai::Schema>();
    wrapped->Type = "OBJECT";
    wrapped->Properties[defaultWrapperKey] = out;
    wrapped->Required = {defaultWrapperKey};
    key = defaultWrapperKey;
  }
  std::string desc = finishTaskDescription + (out ? finishTaskSchemaSuffix : "");
  return R::Ok(std::make_shared<FinishTaskTool>(desc, wrapped, key));
}

}  // namespace toolinternal
}  // namespace adk
}  // namespace moonds

// Port of agent/llm_agent.go: LLMAgent, the agent that calls a language model,
// and the agent tree it lives in (sub-agents and the parent link).
#pragma once

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/agent.h"
#include "moonds/adk/base.h"
#include "moonds/adk/event.h"
#include "moonds/adk/llm.h"
#include "moonds/adk/tool.h"
#include "moonds/adk/tool_process.h"
#include "moonds/genai/schema.h"
#include "moonds/genai/types.h"

namespace moonds {
namespace adk {

// An agent that has a name, a description, sub-agents and (once adopted) a
// parent. Adopting a sub-agent sets its parent link to the adopter.
class TreeAgent : public Agent {
 public:
  TreeAgent(std::string name, std::string description) : name_(std::move(name)), desc_(std::move(description)) {}
  std::string Name() const override { return name_; }
  std::string Description() const override { return desc_; }
  const std::vector<std::shared_ptr<Agent>>& SubAgents() const noexcept { return subs_; }
  Agent* ParentAgent() const noexcept { return parent_; }

  // Appends `sub` to the sub-agents and makes this agent its parent.
  void AddSubAgent(std::shared_ptr<Agent> sub) {
    if (!sub) return;
    if (auto* t = dynamic_cast<TreeAgent*>(sub.get())) t->parent_ = this;
    subs_.push_back(std::move(sub));
  }

 private:
  std::string name_;
  std::string desc_;
  std::vector<std::shared_ptr<Agent>> subs_;
  Agent* parent_ = nullptr;
};

// The sub-agents of any agent: empty for an agent outside the tree.
inline const std::vector<std::shared_ptr<Agent>>& SubAgentsOf(const Agent* a) {
  static const std::vector<std::shared_ptr<Agent>> kNone;
  if (auto* t = dynamic_cast<const TreeAgent*>(a)) return t->SubAgents();
  return kNone;
}
// The parent of any agent: nullptr for a root or an agent outside the tree.
inline Agent* ParentOf(const Agent* a) {
  if (auto* t = dynamic_cast<const TreeAgent*>(a)) return t->ParentAgent();
  return nullptr;
}

// LLMAgentConfig: the fields an LLMAgent is built from.
struct LLMAgentConfig {
  std::string Name;
  std::string Description;
  adk::Model* Model = nullptr;
  std::string Instruction;
  std::vector<std::shared_ptr<Tool>> Tools;
  std::vector<std::shared_ptr<Agent>> SubAgents;
  // Prevents the model from transferring control to the parent agent.
  bool DisallowTransferToParent = false;
  // Prevents the model from transferring control to peer agents.
  bool DisallowTransferToPeers = false;
};

// type LLMAgent struct. Run builds one LLM request from the invocation's user
// content, the instruction and the tools' declarations, calls the model once
// and yields one event per model response, authored by the agent.
class LLMAgent : public TreeAgent {
 public:
  explicit LLMAgent(LLMAgentConfig cfg)
      : TreeAgent(cfg.Name, cfg.Description),
        model_(cfg.Model),
        instruction_(std::move(cfg.Instruction)),
        tools_(std::move(cfg.Tools)),
        disallowParent_(cfg.DisallowTransferToParent),
        disallowPeers_(cfg.DisallowTransferToPeers) {
    for (auto& s : cfg.SubAgents) AddSubAgent(std::move(s));
  }
  static std::shared_ptr<LLMAgent> New(LLMAgentConfig cfg) { return std::make_shared<LLMAgent>(std::move(cfg)); }

  std::string Name() const override;
  std::string Description() const override;
  Result<EventStream> Run(Context& ctx, InvocationContext* parentCtx) override;

  adk::Model* Model() const noexcept { return model_; }
  const std::string& Instruction() const noexcept { return instruction_; }
  const std::vector<std::shared_ptr<Tool>>& Tools() const noexcept { return tools_; }
  bool DisallowTransferToParent() const noexcept { return disallowParent_; }
  bool DisallowTransferToPeers() const noexcept { return disallowPeers_; }
  // The schema of the agent's output (nil: free-form text).
  const std::shared_ptr<genai::Schema>& OutputSchema() const noexcept { return outputSchema_; }
  LLMAgent& SetOutputSchema(std::shared_ptr<genai::Schema> s) {
    outputSchema_ = std::move(s);
    return *this;
  }
  // The generation config the agent's model calls use; the runner's default
  // compaction summarizer is built with the same config.
  const genai::GenerateContentConfig& GenerateContentConfig() const noexcept { return genConfig_; }
  LLMAgent& SetGenerateContentConfig(genai::GenerateContentConfig c) {
    genConfig_ = std::move(c);
    return *this;
  }

  // Builds the request Run sends: the user content (if any), the instruction
  // as system instruction, and each tool's ProcessRequest applied in order.
  // The first tool error is returned and the request is not used.
  Result<std::shared_ptr<LLMRequest>> BuildRequest(Context& ctx, InvocationContext* ic) const {
    auto req = std::make_shared<LLMRequest>();
    req->Model = model_;
    req->GenerateConfig = std::make_shared<genai::GenerateContentConfig>();
    req->GenerateConfig->system_instruction = instruction_;
    if (ic && ic->UserContent) req->Contents.push_back(*ic->UserContent);
    if (Err e = ProcessToolRequests(ctx, ic, tools_, req.get())) return Result<std::shared_ptr<LLMRequest>>::Fail(*e);
    return Result<std::shared_ptr<LLMRequest>>::Ok(std::move(req));
  }

 private:
  adk::Model* model_;
  std::string instruction_;
  std::vector<std::shared_ptr<Tool>> tools_;
  bool disallowParent_;
  bool disallowPeers_;
  std::shared_ptr<genai::Schema> outputSchema_;
  genai::GenerateContentConfig genConfig_{};
};

inline std::string LLMAgent::Name() const { return TreeAgent::Name(); }
inline std::string LLMAgent::Description() const { return TreeAgent::Description(); }

inline Result<EventStream> LLMAgent::Run(Context& ctx, InvocationContext* parentCtx) {
  if (ctx.cancelled) return Result<EventStream>::Fail(GoError{"context canceled"});
  if (!model_) return Result<EventStream>::Fail(GoError{"LLMAgent \"" + Name() + "\": model is not set"});
  auto built = BuildRequest(ctx, parentCtx);
  if (!built.ok()) return Result<EventStream>::Fail(*built.error());
  auto req = built.value();
  bool stream = parentCtx && parentCtx->RunConfig && parentCtx->RunConfig->StreamingMode == StreamingModeSSE;
  auto gen = model_->GenerateContent(ctx, req.get(), stream);
  if (!gen.ok()) return Result<EventStream>::Fail(*gen.error());
  LLMResponseStream responses = gen.value();
  std::string invocationID = parentCtx ? parentCtx->InvocationID : std::string();
  std::string branch = parentCtx ? parentCtx->Branch : std::string();
  std::string author = Name();
  EventStream out = [req, responses, invocationID, branch, author](
                        const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
    responses([&](LLMResponseStream::Elem r, Err e) {
      if (e) return yield(nullptr, std::move(e));
      auto ev = NewEvent(invocationID);
      ev->Author = author;
      ev->Branch = branch;
      ev->LLMResponse = std::move(r);
      return yield(std::move(ev), std::nullopt);
    });
  };
  return Result<EventStream>::Ok(std::move(out));
}

}  // namespace adk
}  // namespace moonds

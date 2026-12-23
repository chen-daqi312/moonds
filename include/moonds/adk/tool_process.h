// Port of tool.go's request preparation: each tool's ProcessRequest is
// applied to the outgoing LLM request in order (declaring the tool,
// preprocessing it); the request each tool leaves is what the next one
// receives, and the first error aborts the preparation.
#pragma once

#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/llm.h"
#include "moonds/adk/tool.h"

namespace moonds {
namespace adk {

// Applies tools[i].ProcessRequest(ctx, tc_i, req) for i = 0.. in order, each
// with a fresh ToolContext for the invocation (no call yet, no actions).
// Nil tools are skipped. With no tools the request is left unchanged. The
// first error is returned and no later tool runs.
inline Err ProcessToolRequests(Context& ctx, InvocationContext* ic, const std::vector<std::shared_ptr<Tool>>& tools,
                               LLMRequest* req) {
  for (const auto& t : tools) {
    if (!t) continue;
    ToolContext tc = ToolContext::ForCall(ic, "");
    if (Err e = t->ProcessRequest(ctx, &tc, req)) return e;
  }
  return std::nullopt;
}

// The "add this tool to the LLM request" use case: appends name to the
// request's declared tools (creating the config if absent). Tools already
// declared are never removed.
inline void DeclareTool(LLMRequest* req, const std::string& name) {
  if (!req->GenerateConfig) req->GenerateConfig = std::make_shared<genai::GenerateContentConfig>();
  req->GenerateConfig->tools.push_back(name);
}

}  // namespace adk
}  // namespace moonds

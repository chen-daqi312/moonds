// Port of tool.go: how tools process an outgoing LLM request.
#pragma once

#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/llm.h"
#include "moonds/adk/tool.h"

namespace moonds {
namespace adk {

// "Adding this tool to the LLM request": declares `name` in the request's
// GenerateConfig (created if absent). Every earlier tool and the system
// instruction are kept; declaring an already-declared tool changes nothing.
inline Err DeclareTool(const std::string& name, ToolContext* /*tc*/, LLMRequest* req) {
  if (!req) return MakeErr("tool: nil request");
  if (!req->GenerateConfig) req->GenerateConfig = std::make_shared<genai::GenerateContentConfig>();
  for (const auto& t : req->GenerateConfig->tools)
    if (t == name) return std::nullopt;
  req->GenerateConfig->tools.push_back(name);
  return std::nullopt;
}

// Several tools process the request in order. The first error aborts and is
// returned, and the caller's request is left exactly as it was: tools run on
// a copy that replaces the request only when every tool succeeded.
inline Err ProcessRequestAll(Context& ctx, const std::vector<Tool*>& tools, ToolContext* tc, LLMRequest* req) {
  if (!req) return MakeErr("tool: nil request");
  LLMRequest work = *req;
  if (work.GenerateConfig) work.GenerateConfig = std::make_shared<genai::GenerateContentConfig>(*work.GenerateConfig);
  for (Tool* t : tools) {
    if (!t) return MakeErr("tool: nil tool");
    if (Err e = t->ProcessRequest(ctx, tc, &work)) return e;
  }
  *req = std::move(work);
  return std::nullopt;
}

}  // namespace adk
}  // namespace moonds

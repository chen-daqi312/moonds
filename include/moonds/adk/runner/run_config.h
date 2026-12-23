// Port of agent/run_config.go (StreamingMode, RunConfig) and the runner
// behaviour its fields select.
#pragma once
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/agent.h"
#include "moonds/adk/llm.h"
#include "moonds/adk/runner/app_runner.h"

namespace moonds {
namespace adk {
namespace runner {

// run_config.go declares exactly two streaming modes: "none" and "sse".
inline std::vector<StreamingMode> RunConfigStreamingModes() { return {StreamingModeNone, StreamingModeSSE}; }
inline bool IsRunConfigStreamingMode(const StreamingMode& m) { return m == StreamingModeNone || m == StreamingModeSSE; }

// Delivers a model's responses under a streaming mode. SSE is one-way and
// streams every part immediately as generated (partials included); with
// "none" only complete (non-partial) responses reach the caller.
inline std::vector<std::shared_ptr<LLMResponse>> DeliverResponses(const StreamingMode& mode,
                                                                  const LLMResponseStream& s) {
  const bool sse = mode == StreamingModeSSE;
  std::vector<std::shared_ptr<LLMResponse>> out;
  s([&](LLMResponseStream::Elem r, Err e) {
    if (e) return false;
    if (r && (sse || !r->Partial)) out.push_back(r);
    return true;
  });
  return out;
}

// One blob part of the user input (image, file, ...).
struct InputBlob {
  std::string MimeType;
  std::string Data;
};

// SaveInputBlobsAsArtifacts: when set, the runner saves every blob part of
// the user input as an artifact named artifact_<invocation>_<index>; the
// names saved are returned. When unset nothing is saved.
inline Result<std::vector<std::string>> SaveInputBlobs(const AgentRunConfig& cfg, ArtifactService& arts,
                                                       const std::string& app, const std::string& user,
                                                       const std::string& session, const std::string& invocationID,
                                                       const std::vector<InputBlob>& blobs) {
  std::vector<std::string> saved;
  if (!cfg.SaveInputBlobsAsArtifacts) return Result<std::vector<std::string>>::Ok(std::move(saved));
  for (std::size_t i = 0; i < blobs.size(); ++i) {
    std::string name = "artifact_" + invocationID + "_" + std::to_string(i);
    auto v = arts.Save(app, user, session, name, blobs[i].Data);
    if (!v.ok()) return Result<std::vector<std::string>>::Fail(*v.error());
    saved.push_back(std::move(name));
  }
  return Result<std::vector<std::string>>::Ok(std::move(saved));
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds

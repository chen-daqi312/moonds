// agent/live.go: a working LiveSession over an in-process stream, and the
// LiveRunConfig rules it follows.
#pragma once
#include <algorithm>
#include <cstdint>
#include <memory>
#include <mutex>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/live_session.h"

namespace moonds {
namespace adk {

// A function response the client sends back for a tool call, carried as a
// Content part "function_response:<id>:<payload>".
inline std::string FunctionResponsePart(const std::string& id, const std::string& payload) {
  return "function_response:" + id + ":" + payload;
}
inline bool IsFunctionResponsePart(const std::string& p) { return p.rfind("function_response:", 0) == 0; }

// MaxLLMCalls = 0 means unlimited.
inline bool AllowsLLMCall(const LiveRunConfig& cfg, int callsSoFar) {
  return cfg.MaxLLMCalls <= 0 || callsSoFar < cfg.MaxLLMCalls;
}
// ResponseModalities: the modalities the model should answer in.
inline bool WantsModality(const LiveRunConfig& cfg, const std::string& m) {
  return std::find(cfg.ResponseModalities.begin(), cfg.ResponseModalities.end(), m) != cfg.ResponseModalities.end();
}

// What the stream received, in order.
struct LiveStreamLog {
  std::vector<LiveRequest> Requests;
  std::vector<std::vector<uint8_t>> SavedBlobs;  // only with SaveLiveBlob
  int ActivityStarts = 0;
  int ActivityEnds = 0;
  std::vector<std::string> FunctionResponses;  // ids replied to
  bool Closed = false;
};

// Send delivers one client event; Close ends the bidirectional stream, after
// which Send fails. A request carries realtime input or content.
class StreamLiveSession final : public LiveSession {
 public:
  explicit StreamLiveSession(LiveRunConfig cfg) : cfg_(std::move(cfg)) {}
  Err Send(const LiveRequest& req) override {
    std::lock_guard<std::mutex> l(mu_);
    if (log_.Closed) return MakeErr("session is closed");
    if (!req.realtimeInput && !req.content) return MakeErr("live request is empty");
    if (req.realtimeInput) {
      const auto& in = *req.realtimeInput;
      if (in.IsBlob() && cfg_.SaveLiveBlob) log_.SavedBlobs.push_back(in.blob_data);
      if (in.IsActivityStart()) ++log_.ActivityStarts;
      if (in.IsActivityEnd()) ++log_.ActivityEnds;
    }
    if (req.content)
      for (const auto& p : req.content->parts)
        if (IsFunctionResponsePart(p)) {
          auto rest = p.substr(std::string("function_response:").size());
          log_.FunctionResponses.push_back(rest.substr(0, rest.find(':')));
        }
    log_.Requests.push_back(req);
    return std::nullopt;
  }
  Err Close() override {
    std::lock_guard<std::mutex> l(mu_);
    if (log_.Closed) return MakeErr("session already closed");
    log_.Closed = true;
    return std::nullopt;
  }
  LiveStreamLog Log() const {
    std::lock_guard<std::mutex> l(mu_);
    return log_;
  }

 private:
  LiveRunConfig cfg_;
  mutable std::mutex mu_;
  LiveStreamLog log_;
};

}  // namespace adk
}  // namespace moonds

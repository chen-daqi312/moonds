// Port of model/llm.go: the LLM interface and its request / response.
#pragma once

#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/genai/client.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace model {

using adk::Context;
using adk::Err;

struct LLMRequest;
struct LLMResponse;

// The stream GenerateContent returns: iter.Seq2[*LLMResponse, error].
using LLMResponseSeq = iter::Seq2<std::shared_ptr<LLMResponse>, Err>;

// type LLM interface { Name() string; GenerateContent(ctx, req, stream bool) iter.Seq2 }.
// Streaming and non-streaming calls go through the same method.
class LLM {
 public:
  virtual ~LLM() = default;
  virtual std::string Name() const = 0;
  virtual LLMResponseSeq GenerateContent(Context& ctx, LLMRequest* req, bool stream) = 0;
};

// type LLMRequest struct.
struct LLMRequest {
  std::string Model;                           // model identifier
  std::vector<genai::Content> Contents;        // ordered: earlier turns first
  std::shared_ptr<genai::CallConfig> Config;   // optional
  std::map<std::string, std::shared_ptr<void>> Tools;  // json:"-"

  // JSON form: Tools is never serialised.
  std::string ToJSON() const;
};

// type LLMResponse struct.
struct LLMResponse {
  std::shared_ptr<genai::Content> Content;  // the first candidate's content
  std::shared_ptr<genai::CitationMetadata> CitationMetadata;
  std::shared_ptr<genai::GroundingMetadata> GroundingMetadata;
  std::shared_ptr<genai::UsageMetadata> UsageMetadata;
  std::map<std::string, std::string> CustomMetadata;  // caller-defined key/values
  std::shared_ptr<genai::LogprobsResult> LogprobsResult;  // per-token probabilities
  std::shared_ptr<genai::Transcription> InputTranscription;
  std::shared_ptr<genai::Transcription> OutputTranscription;
  std::string ModelVersion;
  // A partial streaming event (plain text only). The runner fully processes
  // only the final non-partial event; partial events go downstream as-is.
  bool Partial = false;
  // The response is complete (streaming only).
  bool TurnComplete = false;
  // The LLM was interrupted (e.g. the user interrupted a bidi stream). Not
  // exclusive with TurnComplete.
  bool Interrupted = false;
  std::string SessionResumptionHandle;  // resumes a bidi streaming session
  std::string ErrorCode;
  std::string ErrorMessage;
  std::string FinishReason;  // why generation ended
  double AvgLogprobs = 0.0;  // average log-probability of the response
};

// How a runner consumes a stream: partial events are forwarded downstream
// unchanged, only non-partial events are fully processed. Stops at the first
// error, which it returns.
inline Err ConsumeForRunner(const LLMResponseSeq& seq,
                            const std::function<void(const std::shared_ptr<LLMResponse>&)>& forward,
                            const std::function<void(const std::shared_ptr<LLMResponse>&)>& process) {
  Err out;
  if (!seq) return out;
  seq([&](std::shared_ptr<LLMResponse> r, Err e) {
    if (e) {
      out = std::move(e);
      return false;
    }
    if (r && r->Partial)
      forward(r);
    else
      process(r);
    return true;
  });
  return out;
}

namespace detail {
inline std::string JSONString(const std::string& s) {
  std::string o = "\"";
  for (unsigned char c : s) {
    switch (c) {
      case '"': o += "\\\""; break;
      case '\\': o += "\\\\"; break;
      case '\n': o += "\\n"; break;
      case '\r': o += "\\r"; break;
      case '\t': o += "\\t"; break;
      default:
        if (c < 0x20) {
          static const char* hex = "0123456789abcdef";
          o += "\\u00";
          o += hex[c >> 4];
          o += hex[c & 15];
        } else {
          o += static_cast<char>(c);
        }
    }
  }
  return o + "\"";
}
}  // namespace detail

inline std::string LLMRequest::ToJSON() const {
  std::string o = "{\"model\":" + detail::JSONString(Model) + ",\"contents\":[";
  for (size_t i = 0; i < Contents.size(); ++i) {
    if (i) o += ",";
    o += "{\"role\":" + detail::JSONString(Contents[i].role) + ",\"parts\":[";
    for (size_t j = 0; j < Contents[i].parts.size(); ++j)
      o += (j ? "," : "") + std::string("{\"text\":") + detail::JSONString(Contents[i].parts[j]) + "}";
    o += "]}";
  }
  o += "]";
  if (Config && Config->generate) {
    const auto& g = *Config->generate;
    o += ",\"config\":{\"systemInstruction\":" + detail::JSONString(g.system_instruction) +
         ",\"temperature\":" + std::to_string(g.temperature) +
         ",\"maxOutputTokens\":" + std::to_string(g.max_output_tokens) + "}";
  }
  return o + "}";
}

}  // namespace model
}  // namespace moonds

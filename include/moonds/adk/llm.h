// Port of llm.go: the language-model boundary.
#pragma once

#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/adk/tool.h"
#include "moonds/genai/types.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace adk {

struct LLMRequest;
class LLMResponseStream;

// type Model interface { Name(); GenerateContent(ctx, req, stream) }.
// A model is determined by its name and its generate function; GenerateContent
// yields either a response stream or an error, for stream = true and false.
class Model {
 public:
  virtual ~Model() = default;
  virtual std::string Name() const = 0;
  virtual Result<LLMResponseStream> GenerateContent(Context& ctx, LLMRequest* req, bool stream) = 0;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type LLMRequest struct { Model; Contents; GenerateConfig }.
// The zero request has no model, no contents and no config.
struct LLMRequest {
  adk::Model* Model = nullptr;
  std::vector<genai::Content> Contents;
  std::shared_ptr<genai::GenerateContentConfig> GenerateConfig;

  // AppendInstructions: as written in the reference, panics("unimplemented")
  // for every request and every argument list, including the empty one.
  void AppendInstructions(const std::vector<std::string>& instructions);
  // AppendTools: as written, panics("unimplemented") for every argument list.
  void AppendTools(const std::vector<Tool*>& tools);
};

inline void LLMRequest::AppendInstructions(const std::vector<std::string>& /*instructions*/) {
  GoPanic("unimplemented");
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

inline void LLMRequest::AppendTools(const std::vector<Tool*>& /*tools*/) { GoPanic("unimplemented"); }

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type LLMResponse struct. Go zero values as defaults.
struct LLMResponse {
  std::shared_ptr<genai::Content> Content;
  std::shared_ptr<genai::GroundingMetadata> GroundingMetadata;
  // Only used in streaming mode and when the content is plain text.
  bool Partial = false;
  // Only used in streaming mode.
  bool TurnComplete = false;
  // Flag indicating that the LLM was interrupted.
  bool Interrupted = false;
  int ErrorCode = 0;
  std::string ErrorMessage;

  // "provides the first candidate response from the model if available".
  static LLMResponse FromCandidates(const std::vector<genai::Content>& candidates) {
    LLMResponse r;
    if (!candidates.empty()) r.Content = std::make_shared<genai::Content>(candidates.front());
    return r;
  }

  // An error response: non-zero ErrorCode or non-empty ErrorMessage.
  bool IsError() const noexcept { return ErrorCode != 0 || !ErrorMessage.empty(); }

  // Partial => streaming && plain text; TurnComplete => streaming.
  template <class IsPlainText>
  bool FlagsWellFormed(IsPlainText&& is_plain_text, bool streaming) const {
    if (Partial && !(streaming && is_plain_text(Content.get()))) return false;
    if (TurnComplete && !streaming) return false;
    return true;
  }
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type LLMResponseStream iter.Seq2[*LLMResponse, error].
// A defined type (not an alias) over the ordered (response, error) pairs.
class LLMResponseStream {
 public:
  using Elem = std::shared_ptr<LLMResponse>;
  using Yield = std::function<bool(Elem, Err)>;

  LLMResponseStream() = default;
  explicit LLMResponseStream(iter::Seq2<Elem, Err> seq) : seq_(std::move(seq)) {}

  static LLMResponseStream FromPairs(std::vector<std::pair<Elem, Err>> pairs) {
    return LLMResponseStream(iter::FromPairs<Elem, Err>(std::move(pairs)));
  }

  // Range over the stream; stops after the pair on which yield returns false.
  void operator()(const Yield& yield) const {
    if (seq_) seq_(yield);
  }

 private:
  iter::Seq2<Elem, Err> seq_;
};

// Responses delivered to a consumer that stops at the first error: always a
// prefix of the stream.
inline std::vector<std::shared_ptr<LLMResponse>> Collect(const LLMResponseStream& s) {
  std::vector<std::shared_ptr<LLMResponse>> out;
  s([&](LLMResponseStream::Elem r, Err e) {
    if (e) return false;
    out.push_back(std::move(r));
    return true;
  });
  return out;
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
// In streaming mode the model's turn is everything up to and including the
// first response whose TurnComplete is set; nothing after it belongs to the
// turn. Ranging stops at the first error, which is returned.
inline std::pair<std::vector<std::shared_ptr<LLMResponse>>, Err> Turn(const LLMResponseStream& s) {
  std::pair<std::vector<std::shared_ptr<LLMResponse>>, Err> out;
  s([&](LLMResponseStream::Elem r, Err e) {
    if (e) {
      out.second = std::move(e);
      return false;
    }
    bool done = r && r->TurnComplete;
    out.first.push_back(std::move(r));
    return !done;
  });
  return out;
}
}  // namespace adk
}  // namespace moonds

// Port of model/genai.go: the Gemini-backed adk.Model.
#pragma once

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/llm.h"
#include "moonds/genai/client.h"

namespace moonds {
namespace adk {
namespace model {

// type GeminiModel struct { client *genai.Client; name string }.
class GeminiModel : public Model {
 public:
  GeminiModel(std::shared_ptr<genai::Client> client, std::string name)
      : client_(std::move(client)), name_(std::move(name)) {}

  std::string Name() const override;
  Result<LLMResponseStream> GenerateContent(Context& ctx, LLMRequest* req, bool stream) override;

  const std::shared_ptr<genai::Client>& client() const noexcept { return client_; }

 private:
  std::shared_ptr<genai::Client> client_;
  std::string name_;
};

// NewGeminiModel(ctx, model, cfg): fails exactly when genai.NewClient fails,
// with that error; otherwise the model holds the client and the given name.
// A null cfg is the zero ClientConfig.
inline Result<std::shared_ptr<GeminiModel>> NewGeminiModel(Context& ctx, const std::string& model,
                                                           const genai::ClientConfig* cfg) {
  using R = Result<std::shared_ptr<GeminiModel>>;
  genai::ClientConfig zero;
  auto client = genai::Client::New(ctx, cfg ? *cfg : zero);
  if (!client.ok()) return R::Fail(*client.error());
  return R::Ok(std::make_shared<GeminiModel>(client.value(), model));
}

// Name() returns the model name stored at construction.
inline std::string GeminiModel::Name() const { return name_; }

}  // namespace model
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
namespace model {
namespace genai_detail {

// Streaming: complete := FinishReason != ""; TurnComplete = complete,
// Partial = !complete, Interrupted = false; content and grounding metadata
// come from the first candidate.
inline std::shared_ptr<LLMResponse> StreamResponse(const genai::Candidate& c) {
  auto r = std::make_shared<LLMResponse>();
  bool complete = !c.finish_reason.empty();
  r->Content = c.content;
  r->GroundingMetadata = c.grounding_metadata;
  r->TurnComplete = complete;
  r->Partial = !complete;
  r->Interrupted = false;
  return r;
}

// Unary: the first candidate, neither partial, turn-complete nor interrupted.
inline std::shared_ptr<LLMResponse> UnaryResponse(const genai::Candidate& c) {
  auto r = std::make_shared<LLMResponse>();
  r->Content = c.content;
  r->GroundingMetadata = c.grounding_metadata;
  return r;
}

}  // namespace genai_detail

// GenerateContent(ctx, req, stream). The returned stream sends the request
// when it is ranged.
//  * no client: one error "model uninitialized", then the stream ends;
//  * stream = true: upstream items forwarded in order; an upstream error is
//    yielded and ends the stream; a response with no candidates yields
//    "empty response" and ends it; when yield returns false nothing more is
//    read;
//  * stream = false: exactly one item, the error, "empty response", or the
//    first candidate.
inline Result<LLMResponseStream> GeminiModel::GenerateContent(Context& ctx, LLMRequest* req, bool stream) {
  using R = Result<LLMResponseStream>;
  using Yield = LLMResponseStream::Yield;
  if (!client_)
    return R::Ok(LLMResponseStream([](const Yield& yield) { yield(nullptr, MakeErr("model uninitialized")); }));

  std::vector<genai::Content> contents;
  genai::CallConfig call;
  if (req) {
    contents = req->Contents;
    call.generate = req->GenerateConfig;
  }

  if (stream) {
    genai::Client::Stream up = client_->GenerateContentStream(ctx, name_, contents, &call);
    return R::Ok(LLMResponseStream([up](const Yield& yield) {
      up([&](std::shared_ptr<genai::GenerateContentResponse> resp, Err err) {
        if (err) {
          yield(nullptr, std::move(err));
          return false;
        }
        if (!resp || resp->candidates.empty()) {
          yield(nullptr, MakeErr("empty response"));
          return false;
        }
        return yield(genai_detail::StreamResponse(resp->candidates.front()), std::nullopt);
      });
    }));
  }

  std::shared_ptr<genai::Client> client = client_;
  std::string name = name_;
  Context callCtx = ctx;
  return R::Ok(LLMResponseStream([client, name, contents, call, callCtx](const Yield& yield) {
    Context c = callCtx;
    auto resp = client->GenerateContent(c, name, contents, &call);
    if (!resp.ok()) {
      yield(nullptr, resp.error());
      return;
    }
    const auto& r = resp.value();
    if (!r || r->candidates.empty()) {
      yield(nullptr, MakeErr("empty response"));
      return;
    }
    yield(genai_detail::UnaryResponse(r->candidates.front()), std::nullopt);
  }));
}

}  // namespace model
}  // namespace adk
}  // namespace moonds

// Port of model/gemini/gemini.go: the Gemini implementation of model.LLM.
#pragma once

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/genai/client.h"
#include "moonds/model/llm.h"

namespace moonds {
namespace model {
namespace gemini {

using adk::MakeErr;
using adk::Result;

// The adk release and the runtime tag that go into the version header.
inline const std::string& ADKVersion() {
  static const std::string v = "0.1.0";
  return v;
}
inline const std::string& RuntimeVersion() {
  static const std::string v = "go1.24.0";
  return v;
}

// "google-adk/<version> gl-go/<goVersion>".
inline std::string MakeVersionHeader(const std::string& version, const std::string& goVersion) {
  return "google-adk/" + version + " gl-go/" + goVersion;
}

// mergeHeadersInterceptor: a transport that merges the given headers into
// every request before passing it on. A header the request already carries
// keeps its value, prefixed by ours unless it already contains ours.
inline genai::RoundTripper MergeHeadersInterceptor(genai::RoundTripper next, genai::Headers headers) {
  return [next = std::move(next), headers = std::move(headers)](const genai::HTTPRequest& in) {
    genai::HTTPRequest req = in;
    for (const auto& kv : headers) {
      auto it = req.headers.find(kv.first);
      if (it == req.headers.end() || it->second.empty())
        req.headers[kv.first] = kv.second;
      else if (it->second.find(kv.second) == std::string::npos)
        it->second = kv.second + " " + it->second;
    }
    return next(req);
  };
}

class Model : public LLM {
 public:
  std::string Name() const override { return name_; }
  LLMResponseSeq GenerateContent(Context& ctx, LLMRequest* req, bool stream) override;

  const std::shared_ptr<genai::Client>& client() const noexcept { return client_; }
  const std::string& versionHeader() const noexcept { return versionHeader_; }

 private:
  friend Result<std::shared_ptr<Model>> NewModel(Context&, const std::string&, const genai::ClientConfig*);
  Model(std::string name, std::shared_ptr<genai::Client> client, std::string vh)
      : name_(std::move(name)), client_(std::move(client)), versionHeader_(std::move(vh)) {}

  std::string modelName(const LLMRequest* req) const;
  LLMResponseSeq generate(Context& ctx, const std::string& name, LLMRequest* req) const;
  LLMResponseSeq generateStream(Context& ctx, const std::string& name, LLMRequest* req) const;

  std::string name_;
  std::shared_ptr<genai::Client> client_;
  std::string versionHeader_;  // built once, at construction
};

// NewModel(ctx, modelName, cfg).
//  * cfg and its HTTPClient are copied: the caller's structs are never mutated;
//  * a genai.NewClient failure is returned as is, not wrapped;
//  * after the client is created, a set HTTPClient's transport is wrapped with
//    mergeHeadersInterceptor carrying the version header.
inline Result<std::shared_ptr<Model>> NewModel(Context& ctx, const std::string& modelName,
                                               const genai::ClientConfig* cfg) {
  using R = Result<std::shared_ptr<Model>>;
  genai::ClientConfig copy = cfg ? *cfg : genai::ClientConfig{};
  if (copy.http_client) copy.http_client = std::make_shared<genai::HTTPClient>(*copy.http_client);

  auto client = genai::Client::New(ctx, copy);
  if (!client.ok()) return R::Fail(*client.error());

  std::string vh = MakeVersionHeader(ADKVersion(), RuntimeVersion());
  if (copy.http_client)
    copy.http_client->transport =
        MergeHeadersInterceptor(copy.http_client->transport, {{"x-goog-api-client", vh}, {"user-agent", vh}});
  return R::Ok(std::shared_ptr<Model>(new Model(modelName, client.value(), vh)));
}

}  // namespace gemini
}  // namespace model
}  // namespace moonds

namespace moonds {
namespace model {
namespace gemini {

// maybeAppendUserContent: no contents → a user turn asking to follow the
// system instruction; a last turn not from the user → a user turn asking to
// continue. (Texts as in the reference.)
inline void MaybeAppendUserContent(LLMRequest* req) {
  if (req->Contents.empty())
    req->Contents.push_back(
        genai::Content{"user", {"Handle the requests as specified in the System Instruction."}});
  if (req->Contents.back().role != "user")
    req->Contents.push_back(genai::Content{
        "user",
        {"Continue processing previous requests as instructed. Exit or provide a summary if no more outputs are "
         "needed."}});
}

// req.Model, when set (e.g. by a BeforeModelCallback), overrides the name
// given at construction.
inline std::string Model::modelName(const LLMRequest* req) const {
  return req && !req->Model.empty() ? req->Model : name_;
}

namespace detail {
inline std::shared_ptr<LLMResponse> FromResponse(const genai::GenerateContentResponse& resp, bool streaming) {
  const genai::Candidate& c = resp.candidates.front();  // the first candidate
  auto r = std::make_shared<LLMResponse>();
  r->Content = c.content;
  r->CitationMetadata = c.citation_metadata;
  r->GroundingMetadata = c.grounding_metadata;
  r->LogprobsResult = c.logprobs_result;
  r->AvgLogprobs = c.avg_logprobs;
  r->FinishReason = c.finish_reason;
  r->UsageMetadata = resp.usage_metadata;
  r->ModelVersion = resp.model_version;
  if (streaming) {
    r->TurnComplete = !c.finish_reason.empty();
    r->Partial = !r->TurnComplete;
  }
  return r;
}
}  // namespace detail

// generate: one call to the model, one yield: the wrapped error
// "failed to call model: ...", "empty response", or the first candidate.
inline LLMResponseSeq Model::generate(Context& ctx, const std::string& name, LLMRequest* req) const {
  auto client = client_;
  Context c = ctx;
  std::vector<genai::Content> contents = req->Contents;
  genai::CallConfig call = *req->Config;
  return [client, c, name, contents, call](const std::function<bool(std::shared_ptr<LLMResponse>, Err)>& yield) {
    Context cc = c;
    auto resp = client->GenerateContent(cc, name, contents, &call);
    if (!resp.ok()) {
      yield(nullptr, MakeErr("failed to call model: " + resp.error()->msg));
      return;
    }
    if (!resp.value() || resp.value()->candidates.empty()) {
      yield(nullptr, MakeErr("empty response"));
      return;
    }
    yield(detail::FromResponse(*resp.value(), false), std::nullopt);
  };
}

// generateStream: chunks in order; errors wrapped as in generate; a chunk
// with no candidates ends the stream with "empty response".
inline LLMResponseSeq Model::generateStream(Context& ctx, const std::string& name, LLMRequest* req) const {
  genai::Client::Stream up = client_->GenerateContentStream(ctx, name, req->Contents, req->Config.get());
  return [up](const std::function<bool(std::shared_ptr<LLMResponse>, Err)>& yield) {
    up([&](std::shared_ptr<genai::GenerateContentResponse> resp, Err err) {
      if (err) {
        yield(nullptr, MakeErr("failed to call model: " + err->msg));
        return false;
      }
      if (!resp || resp->candidates.empty()) {
        yield(nullptr, MakeErr("empty response"));
        return false;
      }
      return yield(detail::FromResponse(*resp, true), std::nullopt);
    });
  };
}

// GenerateContent: maybeAppendUserContent first; Config, Config.HTTPOptions
// and its Headers are created when nil; x-goog-api-client and user-agent are
// set to the version header; stream picks generateStream, otherwise generate.
inline LLMResponseSeq Model::GenerateContent(Context& ctx, LLMRequest* req, bool stream) {
  MaybeAppendUserContent(req);
  if (!req->Config) req->Config = std::make_shared<genai::CallConfig>();
  if (!req->Config->http_options) req->Config->http_options = std::make_shared<genai::HTTPOptions>();
  if (!req->Config->http_options->headers) req->Config->http_options->headers = genai::Headers{};
  (*req->Config->http_options->headers)["x-goog-api-client"] = versionHeader_;
  (*req->Config->http_options->headers)["user-agent"] = versionHeader_;
  std::string name = modelName(req);
  return stream ? generateStream(ctx, name, req) : generate(ctx, name, req);
}

}  // namespace gemini
}  // namespace model
}  // namespace moonds

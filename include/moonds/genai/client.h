// The genai client the model packages call: candidates, responses, the
// per-call options and an HTTP layer whose transport is supplied by the
// caller (no network library is linked; the transport is the wire).
#pragma once

#include <functional>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>
#include <optional>

#include "moonds/adk/base.h"
#include "moonds/genai/types.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace genai {

using adk::Context;
using adk::Err;
using adk::MakeErr;
using adk::Result;

struct CitationMetadata {
  std::vector<std::string> uris;
};

struct UsageMetadata {
  int prompt_token_count = 0;
  int candidates_token_count = 0;
  int total_token_count = 0;
};

// Per-token log probabilities of the chosen candidate.
struct LogprobsResult {
  std::vector<std::pair<std::string, double>> chosen;
};

struct Transcription {
  std::string text;
  bool finished = false;
};

// genai.Candidate: finish_reason is "" while the candidate is still being
// generated and names the reason once generation of it ended.
struct Candidate {
  std::shared_ptr<Content> content;
  std::shared_ptr<GroundingMetadata> grounding_metadata;
  std::shared_ptr<CitationMetadata> citation_metadata;
  std::shared_ptr<LogprobsResult> logprobs_result;
  std::string finish_reason;
  double avg_logprobs = 0.0;
};

// genai.GenerateContentResponse.
struct GenerateContentResponse {
  std::vector<Candidate> candidates;
  std::shared_ptr<UsageMetadata> usage_metadata;
  std::string model_version;
};

using Headers = std::map<std::string, std::string>;

// genai.HTTPOptions: headers is std::nullopt where Go's map is nil.
struct HTTPOptions {
  std::optional<Headers> headers;
};

// One request as it goes on the wire.
struct HTTPRequest {
  std::string url;
  Headers headers;
  std::string model;
  std::vector<Content> contents;
  std::shared_ptr<GenerateContentConfig> config;
  bool stream = false;
};

// What the wire answers: the ordered chunks (exactly one for a unary call),
// each a response or an error.
using HTTPResult = std::vector<std::pair<std::shared_ptr<GenerateContentResponse>, Err>>;
using RoundTripper = std::function<HTTPResult(const HTTPRequest&)>;

// http.Client: only the transport matters to the port.
struct HTTPClient {
  RoundTripper transport;
};

// genai.ClientConfig.
struct ClientConfig {
  std::string api_key;
  std::string base_url = "https://generativelanguage.googleapis.com/";
  std::shared_ptr<HTTPClient> http_client;
  HTTPOptions http_options;
};

// The per-call config: generation settings plus HTTP options.
struct CallConfig {
  std::shared_ptr<GenerateContentConfig> generate;
  std::shared_ptr<HTTPOptions> http_options;
};

inline const std::string& SDKVersionHeader() {
  static const std::string h = "google-genai-sdk/1.0.0 gl-cpp";
  return h;
}

// genai.Client.
class Client {
 public:
  using Stream = iter::Seq2<std::shared_ptr<GenerateContentResponse>, Err>;

  // genai.NewClient: fails on a cancelled context, a missing API key, or an
  // HTTP client without a transport.
  static Result<std::shared_ptr<Client>> New(Context& ctx, const ClientConfig& cfg) {
    using R = Result<std::shared_ptr<Client>>;
    if (ctx.cancelled) return R::Fail(GoError{"context canceled"});
    if (cfg.api_key.empty()) return R::Fail(GoError{"api key is required for Google AI backend"});
    if (!cfg.http_client || !cfg.http_client->transport)
      return R::Fail(GoError{"genai: HTTP client has no transport"});
    return R::Ok(std::shared_ptr<Client>(new Client(cfg)));
  }

  const ClientConfig& config() const noexcept { return cfg_; }

  // Models.GenerateContent: one request, one response or error.
  Result<std::shared_ptr<GenerateContentResponse>> GenerateContent(Context& ctx, const std::string& model,
                                                                   const std::vector<Content>& contents,
                                                                   const CallConfig* call) const {
    using R = Result<std::shared_ptr<GenerateContentResponse>>;
    if (ctx.cancelled) return R::Fail(GoError{"context canceled"});
    HTTPResult out = cfg_.http_client->transport(Build(model, contents, call, false));
    if (out.empty()) return R::Fail(GoError{"genai: empty HTTP response"});
    if (out.front().second) return R::Fail(*out.front().second);
    return R::Ok(out.front().first);
  }

  // Models.GenerateContentStream: the chunks in order; ranging stops when
  // yield returns false. The request is sent when the stream is ranged.
  Stream GenerateContentStream(Context& ctx, const std::string& model, const std::vector<Content>& contents,
                               const CallConfig* call) const {
    bool cancelled = ctx.cancelled;
    HTTPRequest req = Build(model, contents, call, true);
    RoundTripper rt = cfg_.http_client->transport;
    return [cancelled, req, rt](const std::function<bool(std::shared_ptr<GenerateContentResponse>, Err)>& yield) {
      if (cancelled) {
        yield(nullptr, MakeErr("context canceled"));
        return;
      }
      for (auto& chunk : rt(req))
        if (!yield(chunk.first, chunk.second)) return;
    };
  }

 private:
  explicit Client(ClientConfig cfg) : cfg_(std::move(cfg)) {}

  // Headers: the SDK's own, then the client config's, then the call's (later
  // ones override earlier ones).
  HTTPRequest Build(const std::string& model, const std::vector<Content>& contents, const CallConfig* call,
                    bool stream) const {
    HTTPRequest r;
    r.url = cfg_.base_url + "v1beta/models/" + model + (stream ? ":streamGenerateContent" : ":generateContent");
    r.headers["x-goog-api-client"] = SDKVersionHeader();
    r.headers["user-agent"] = SDKVersionHeader();
    r.headers["x-goog-api-key"] = cfg_.api_key;
    if (cfg_.http_options.headers)
      for (auto& kv : *cfg_.http_options.headers) r.headers[kv.first] = kv.second;
    if (call && call->http_options && call->http_options->headers)
      for (auto& kv : *call->http_options->headers) r.headers[kv.first] = kv.second;
    r.model = model;
    r.contents = contents;
    if (call) r.config = call->generate;
    r.stream = stream;
    return r;
  }

  ClientConfig cfg_;
};

}  // namespace genai
}  // namespace moonds

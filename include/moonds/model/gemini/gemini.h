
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

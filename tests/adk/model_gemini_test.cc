// Unit u32558a27b2, module ModelGemini (model/gemini/gemini.go): one group per
// sentence of the module's "Source semantics".
#include <string>
#include <vector>
#include "check.h"
#include "genai_fake_transport.h"
#include "moonds/model/gemini/gemini.h"

using namespace moonds::model;
using moonds::adk::MakeErr;
namespace gm = moonds::model::gemini;

static std::vector<std::pair<std::shared_ptr<LLMResponse>, Err>> Drain(const LLMResponseSeq& s) {
  std::vector<std::pair<std::shared_ptr<LLMResponse>, Err>> out;
  s([&](std::shared_ptr<LLMResponse> r, Err e) {
    out.emplace_back(r, e);
    return true;
  });
  return out;
}

int main() {
  Context ctx{false};
  const std::string vh = gm::MakeVersionHeader(gm::ADKVersion(), gm::RuntimeVersion());

  // NewModel: version header format "google-adk/<version> gl-go/<goVersion>".
  CHECK(gm::MakeVersionHeader("1.2.3", "go1.24") == "google-adk/1.2.3 gl-go/go1.24");
  CHECK(vh.rfind("google-adk/", 0) == 0 && vh.find(" gl-go/") != std::string::npos);

  // NewModel: Config and HTTPClient are copied — the caller's are not mutated.
  auto wire = std::make_shared<FakeWire>();
  auto cfg = FakeConfig(wire);
  auto callerClient = cfg.http_client;
  auto callerTransportTarget = callerClient->transport.target_type().name();
  auto m = gm::NewModel(ctx, "gemini-2.0-flash", &cfg);
  CHECK(m.ok());
  CHECK(cfg.http_client == callerClient && m.value()->client()->config().http_client != callerClient);
  CHECK(std::string(callerClient->transport.target_type().name()) == callerTransportTarget);
  {
    // A request through the caller's own client carries no ADK header.
    moonds::genai::HTTPRequest raw;
    callerClient->transport(raw);
    CHECK(wire->seen.back().headers.count("x-goog-api-client") == 0);
  }

  // NewModel: genai.NewClient failure is returned unwrapped.
  {
    auto noKey = FakeConfig(wire, "");
    auto e = gm::NewModel(ctx, "m", &noKey);
    CHECK(!e.ok() && e.error()->msg == "api key is required for Google AI backend");
    auto n = gm::NewModel(ctx, "m", nullptr);
    CHECK(!n.ok() && n.error()->msg == "api key is required for Google AI backend");
  }

  // NewModel: the HTTPClient transport is wrapped with mergeHeadersInterceptor;
  // the version header is created once, at construction.
  {
    wire->seen.clear();
    wire->script = {{Chunk("ok", "STOP"), std::nullopt}};
    LLMRequest req;
    req.Contents = {{"user", {"hi"}}};
    Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(wire->seen.size() == 1);
    CHECK(wire->seen[0].headers.at("x-goog-api-client") == vh && wire->seen[0].headers.at("user-agent") == vh);
    CHECK(m.value()->versionHeader() == vh);
    // the interceptor alone: prefixes an existing value, sets a missing one, never duplicates
    moonds::genai::HTTPRequest seen;
    auto rt = gm::MergeHeadersInterceptor([&](const moonds::genai::HTTPRequest& r) { seen = r; return moonds::genai::HTTPResult{}; },
                                          {{"user-agent", "adk/1"}, {"x-extra", "e"}});
    moonds::genai::HTTPRequest in;
    in.headers["user-agent"] = "genai/9";
    rt(in);
    CHECK(seen.headers.at("user-agent") == "adk/1 genai/9" && seen.headers.at("x-extra") == "e");
    rt(seen);
    CHECK(seen.headers.at("user-agent") == "adk/1 genai/9");
  }

  // GenerateContent: maybeAppendUserContent is called first.
  {
    wire->seen.clear();
    LLMRequest empty;
    Drain(m.value()->GenerateContent(ctx, &empty, false));
    CHECK(empty.Contents.size() == 1 && empty.Contents[0].role == "user");
    CHECK(empty.Contents[0].parts[0] == "Handle the requests as specified in the System Instruction.");
    LLMRequest modelLast;
    modelLast.Contents = {{"user", {"q"}}, {"model", {"a"}}};
    Drain(m.value()->GenerateContent(ctx, &modelLast, false));
    CHECK(modelLast.Contents.size() == 3 && modelLast.Contents[2].role == "user");
    CHECK(modelLast.Contents[2].parts[0].rfind("Continue processing previous requests as instructed.", 0) == 0);
    CHECK(wire->seen.back().contents.size() == 3);
    LLMRequest userLast;
    userLast.Contents = {{"user", {"q"}}};
    Drain(m.value()->GenerateContent(ctx, &userLast, false));
    CHECK(userLast.Contents.size() == 1);
  }

  // GenerateContent: Config, HTTPOptions and Headers are created lazily; both
  // x-goog-api-client and user-agent get the version header; other headers kept.
  {
    LLMRequest req;
    req.Contents = {{"user", {"q"}}};
    CHECK(!req.Config);
    Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(req.Config && req.Config->http_options && req.Config->http_options->headers);
    CHECK(req.Config->http_options->headers->at("x-goog-api-client") == vh);
    CHECK(req.Config->http_options->headers->at("user-agent") == vh);
    LLMRequest withHdr;
    withHdr.Contents = {{"user", {"q"}}};
    withHdr.Config = std::make_shared<moonds::genai::CallConfig>();
    withHdr.Config->http_options = std::make_shared<moonds::genai::HTTPOptions>();
    withHdr.Config->http_options->headers = moonds::genai::Headers{{"x-trace", "t1"}};
    Drain(m.value()->GenerateContent(ctx, &withHdr, false));
    CHECK(wire->seen.back().headers.at("x-trace") == "t1");
    CHECK(withHdr.Config->http_options->headers->size() == 3);
  }

  // GenerateContent: stream=true → generateStream; stream=false → generate,
  // which makes one call and yields once.
  {
    wire->seen.clear();
    wire->script = {{Chunk("Pa"), std::nullopt}, {Chunk("ris", "STOP"), std::nullopt}};
    LLMRequest req;
    req.Contents = {{"user", {"q"}}};
    auto s = Drain(m.value()->GenerateContent(ctx, &req, true));
    CHECK(wire->seen.size() == 1 && wire->seen[0].stream && s.size() == 2);
    CHECK(s[0].first->Partial && !s[0].first->TurnComplete && s[1].first->TurnComplete && !s[1].first->Partial);
    auto u = Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(wire->seen.size() == 2 && !wire->seen[1].stream && u.size() == 1);
    CHECK(u[0].first->Content->parts[0] == "Pa" && !u[0].first->Partial && !u[0].first->TurnComplete);
  }

  // modelName: req.Model != "" wins (e.g. set by a BeforeModelCallback);
  // otherwise the construction-time name.
  {
    wire->seen.clear();
    wire->script = {{Chunk("ok", "STOP"), std::nullopt}};
    LLMRequest req;
    req.Contents = {{"user", {"q"}}};
    Drain(m.value()->GenerateContent(ctx, &req, false));
    req.Model = "gemini-2.5-pro";  // what a BeforeModelCallback does
    Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(wire->seen.size() == 2 && wire->seen[0].model == "gemini-2.0-flash" && wire->seen[1].model == "gemini-2.5-pro");
    CHECK(m.value()->Name() == "gemini-2.0-flash");
  }

  // generate: zero candidates → "empty response"; failure → wrapped
  // "failed to call model: ..."; the response comes from the FIRST candidate.
  {
    LLMRequest req;
    req.Contents = {{"user", {"q"}}};
    wire->script = {{Chunk("z", "", 0), std::nullopt}};
    auto e = Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(e.size() == 1 && e[0].second && e[0].second->msg == "empty response");
    wire->script = {{nullptr, MakeErr("429 quota")}};
    e = Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(e.size() == 1 && e[0].second && e[0].second->msg == "failed to call model: 429 quota");
    e = Drain(m.value()->GenerateContent(ctx, &req, true));
    CHECK(e.size() == 1 && e[0].second && e[0].second->msg == "failed to call model: 429 quota");
    wire->script = {{Chunk("first", "STOP", 3), std::nullopt}};
    e = Drain(m.value()->GenerateContent(ctx, &req, false));
    CHECK(e.size() == 1 && e[0].first->Content->parts[0] == "first" && e[0].first->FinishReason == "STOP");
  }
  CHECK_EXIT("model_gemini_test");
}

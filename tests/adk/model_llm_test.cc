// Unit u32558a27b2, module ModelLLM (model/llm.go): one group per sentence.
#include <string>
#include <vector>
#include "check.h"
#include "moonds/model/llm.h"

using namespace moonds::model;
using moonds::adk::MakeErr;

struct Scripted : LLM {
  std::vector<std::pair<std::shared_ptr<LLMResponse>, Err>> script;
  std::vector<bool> modes;
  std::string Name() const override { return "scripted-1"; }
  LLMResponseSeq GenerateContent(Context&, LLMRequest*, bool stream) override {
    modes.push_back(stream);
    return moonds::iter::FromPairs(script);
  }
};

static std::shared_ptr<LLMResponse> R(bool partial, std::string t = "x") {
  auto r = std::make_shared<LLMResponse>();
  r->Content = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"model", {t}});
  r->Partial = partial;
  return r;
}

int main() {
  Context ctx{false};
  // LLM interface: Name() returns the model identifier; GenerateContent takes a
  // streaming flag, same method for both modes.
  {
    Scripted m;
    LLM& l = m;
    CHECK(l.Name() == "scripted-1");
    LLMRequest req;
    l.GenerateContent(ctx, &req, true);
    l.GenerateContent(ctx, &req, false);
    CHECK(m.modes == std::vector<bool>({true, false}));
  }
  // LLMRequest: Model identifies the model, Contents is ordered, Config is
  // optional, Tools is excluded from JSON.
  {
    LLMRequest req;
    CHECK(req.Model.empty() && !req.Config);
    req.Model = "gemini-2.0-flash";
    req.Contents = {{"user", {"first"}}, {"model", {"second"}}, {"user", {"third \"q\"\n"}}};
    req.Tools["secret_tool"] = std::make_shared<int>(7);
    std::string j = req.ToJSON();
    CHECK(j.find("\"model\":\"gemini-2.0-flash\"") != std::string::npos);
    CHECK(j.find("first") < j.find("second") && j.find("second") < j.find("third"));
    CHECK(j.find("third \\\"q\\\"\\n") != std::string::npos);
    CHECK(j.find("secret_tool") == std::string::npos && j.find("tools") == std::string::npos);
    CHECK(j.find("config") == std::string::npos);
    req.Config = std::make_shared<moonds::genai::CallConfig>();
    req.Config->generate = std::make_shared<moonds::genai::GenerateContentConfig>();
    req.Config->generate->max_output_tokens = 64;
    CHECK(req.ToJSON().find("\"maxOutputTokens\":64") != std::string::npos);
  }
  // LLMResponse fields: optional metadata, custom key/values, transcriptions,
  // version, error pair, finish reason, logprobs, resumption handle.
  {
    LLMResponse r;
    CHECK(!r.Content && !r.CitationMetadata && !r.GroundingMetadata && !r.UsageMetadata);
    CHECK(!r.LogprobsResult && !r.InputTranscription && !r.OutputTranscription && r.CustomMetadata.empty());
    CHECK(!r.Partial && !r.TurnComplete && !r.Interrupted && r.ErrorCode.empty() && r.ErrorMessage.empty());
    r.CustomMetadata["trace"] = "abc";
    r.ErrorCode = "RESOURCE_EXHAUSTED";
    r.ErrorMessage = "quota";
    r.FinishReason = "STOP";
    r.AvgLogprobs = -0.25;
    r.SessionResumptionHandle = "h1";
    r.LogprobsResult = std::make_shared<moonds::genai::LogprobsResult>();
    r.LogprobsResult->chosen = {{"Par", -0.1}, {"is", -0.4}};
    CHECK(r.CustomMetadata.at("trace") == "abc" && !r.ErrorCode.empty() && !r.ErrorMessage.empty());
    CHECK(r.LogprobsResult->chosen.size() == 2 && r.AvgLogprobs < 0 && r.SessionResumptionHandle == "h1");
    // Interrupted and TurnComplete can coexist.
    r.Interrupted = true;
    r.TurnComplete = true;
    CHECK(r.Interrupted && r.TurnComplete);
  }
  // The runner fully processes only the final non-partial event; partial
  // events are forwarded downstream as-is; ranging stops at an error.
  {
    Scripted m;
    m.script = {{R(true, "Pa"), std::nullopt}, {R(true, "ris"), std::nullopt}, {R(false, "Paris"), std::nullopt}};
    LLMRequest req;
    std::vector<std::shared_ptr<LLMResponse>> forwarded, processed;
    Err e = ConsumeForRunner(m.GenerateContent(ctx, &req, true), [&](auto& r) { forwarded.push_back(r); },
                             [&](auto& r) { processed.push_back(r); });
    CHECK(!e && forwarded.size() == 2 && processed.size() == 1);
    CHECK(forwarded[0] == m.script[0].first && forwarded[1] == m.script[1].first);
    CHECK(processed[0]->Content->parts[0] == "Paris");
    m.script = {{R(true), std::nullopt}, {nullptr, MakeErr("boom")}, {R(false), std::nullopt}};
    processed.clear();
    e = ConsumeForRunner(m.GenerateContent(ctx, &req, true), [](auto&) {}, [&](auto& r) { processed.push_back(r); });
    CHECK(e && e->msg == "boom" && processed.empty());
  }
  CHECK_EXIT("model_llm_test");
}

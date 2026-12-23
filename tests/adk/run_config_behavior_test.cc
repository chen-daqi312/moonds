// Unit uc77548bb9c, module RunConfig (agent/run_config.go): what each field does.
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/runner/run_config.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
std::shared_ptr<LLMResponse> Resp(const std::string& t, bool partial) {
  auto r = std::make_shared<LLMResponse>();
  r->Content = std::make_shared<genai::Content>(genai::Content{"model", {t}});
  r->Partial = partial;
  return r;
}
std::vector<std::string> Texts(const std::vector<std::shared_ptr<LLMResponse>>& rs) {
  std::vector<std::string> out;
  for (const auto& r : rs) out.push_back(r->Content->parts.at(0));
  return out;
}
}  // namespace

int main() {
  auto modes = RunConfigStreamingModes();
  CHECK(modes.size() == 2 && modes[0].str() == "none" && modes[1].str() == "sse");
  CHECK(IsRunConfigStreamingMode(StreamingModeNone) && IsRunConfigStreamingMode(StreamingModeSSE));
  CHECK(!IsRunConfigStreamingMode(StreamingMode()) && !IsRunConfigStreamingMode(StreamingMode("other")));

  auto stream = LLMResponseStream::FromPairs({{Resp("He", true), std::nullopt},
                                              {Resp("Hello", true), std::nullopt},
                                              {Resp("Hello!", false), std::nullopt}});
  // SSE: every part, immediately, in generation order.
  CHECK(Texts(DeliverResponses(StreamingModeSSE, stream)) == std::vector<std::string>({"He", "Hello", "Hello!"}));
  // none: no streaming, only the complete response.
  CHECK(Texts(DeliverResponses(StreamingModeNone, stream)) == std::vector<std::string>({"Hello!"}));
  AgentRunConfig cfg;
  cfg.StreamingMode = StreamingModeSSE;
  CHECK(DeliverResponses(cfg.StreamingMode, stream).size() == 3);

  // SaveInputBlobsAsArtifacts.
  InMemoryArtifactService arts;
  std::vector<InputBlob> blobs{{"image/png", "PNG"}, {"application/pdf", "PDF"}};
  AgentRunConfig off;
  auto none = SaveInputBlobs(off, arts, "app", "u", "s", "inv", blobs);
  CHECK(none.ok() && none.value().empty() && !arts.Load("app", "u", "s", "artifact_inv_0").ok());
  AgentRunConfig on;
  on.SaveInputBlobsAsArtifacts = true;
  auto saved = SaveInputBlobs(on, arts, "app", "u", "s", "inv", blobs);
  CHECK(saved.ok() && saved.value() == std::vector<std::string>({"artifact_inv_0", "artifact_inv_1"}));
  CHECK(arts.Load("app", "u", "s", "artifact_inv_0").value() == "PNG");
  CHECK(arts.Load("app", "u", "s", "artifact_inv_1").value() == "PDF");
  CHECK_EXIT("adk_run_config_behavior_test");
}

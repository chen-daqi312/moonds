// Unit u32558a27b2, module LlmRequestResponse (llm.go): one group per sentence
// of the module's "Source semantics".
#include <string>
#include <vector>
#include "check.h"
#include "moonds/adk/llm.h"

using namespace moonds::adk;
using moonds::genai::Content;

struct NamedModel : Model {
  std::string name;
  std::vector<std::pair<std::shared_ptr<LLMResponse>, Err>> script;
  bool lastStream = false;
  explicit NamedModel(std::string n) : name(std::move(n)) {}
  std::string Name() const override { return name; }
  Result<LLMResponseStream> GenerateContent(Context&, LLMRequest*, bool stream) override {
    lastStream = stream;
    return Result<LLMResponseStream>::Ok(LLMResponseStream::FromPairs(script));
  }
};

static std::shared_ptr<LLMResponse> Text(std::string t) {
  auto r = std::make_shared<LLMResponse>();
  r->Content = std::make_shared<Content>(Content{"model", {std::move(t)}});
  return r;
}

int main() {
  Context ctx{false};
  // 1. A model exposes Name() and GenerateContent(ctx, req, stream) returning a stream.
  {
    NamedModel m("gemini-x");
    CHECK(m.Name() == "gemini-x");
    LLMRequest req;
    for (bool s : {true, false}) {
      auto st = m.GenerateContent(ctx, &req, s);
      CHECK(st.ok() && m.lastStream == s);
    }
  }
  // 2. LLMRequest carries the model, the contents and the generation config.
  {
    NamedModel m("n");
    LLMRequest req;
    CHECK(req.Model == nullptr && req.Contents.empty() && !req.GenerateConfig);
    req.Model = &m;
    req.Contents = {Content{"user", {"a"}}, Content{"model", {"b"}}};
    req.GenerateConfig = std::make_shared<moonds::genai::GenerateContentConfig>();
    req.GenerateConfig->temperature = 0.5f;
    CHECK(req.Model->Name() == "n" && req.Contents.size() == 2 && req.Contents[1].parts[0] == "b");
    CHECK(req.GenerateConfig->temperature == 0.5f);
  }
  // 3. AppendInstructions and AppendTools panic "unimplemented" for any argument.
  {
    LLMRequest req;
    CHECK_PANICS(req.AppendInstructions({}), "unimplemented");
    CHECK_PANICS(req.AppendInstructions({"be brief", "be kind"}), "unimplemented");
    CHECK_PANICS(req.AppendTools({}), "unimplemented");
    CHECK_PANICS(req.AppendTools({nullptr}), "unimplemented");
  }
  // 4. LLMResponse is built from the first candidate if there is one.
  {
    auto r = LLMResponse::FromCandidates({Content{"model", {"first"}}, Content{"model", {"second"}}});
    CHECK(r.Content && r.Content->parts[0] == "first");
    CHECK(!r.Partial && !r.TurnComplete && !r.Interrupted && !r.IsError());
    auto none = LLMResponse::FromCandidates({});
    CHECK(!none.Content);
  }
  // 5. Partial only in streaming mode for plain-text content; TurnComplete only
  //    in streaming mode; Interrupted marks a cut-off generation.
  {
    auto plain = [](const Content* c) { return c != nullptr; };
    LLMResponse r;
    r.Content = std::make_shared<Content>(Content{"model", {"t"}});
    r.Partial = true;
    CHECK(r.FlagsWellFormed(plain, true) && !r.FlagsWellFormed(plain, false));
    LLMResponse noText;
    noText.Partial = true;
    CHECK(!noText.FlagsWellFormed(plain, true));
    LLMResponse done;
    done.TurnComplete = true;
    CHECK(done.FlagsWellFormed(plain, true) && !done.FlagsWellFormed(plain, false));
    LLMResponse cut;
    cut.Interrupted = true;
    CHECK(cut.Interrupted && cut.FlagsWellFormed(plain, false) && cut.FlagsWellFormed(plain, true));
    LLMResponse zero;
    CHECK(zero.FlagsWellFormed(plain, false) && zero.FlagsWellFormed(plain, true));
  }
  // 6. ErrorCode / ErrorMessage are zero on success.
  {
    LLMResponse ok;
    CHECK(ok.ErrorCode == 0 && ok.ErrorMessage.empty() && !ok.IsError());
    LLMResponse code;
    code.ErrorCode = 429;
    LLMResponse msg;
    msg.ErrorMessage = "quota";
    CHECK(code.IsError() && msg.IsError());
  }
  // 7. The stream may be abandoned by the consumer at any point.
  {
    NamedModel m("n");
    m.script = {{Text("a"), std::nullopt}, {Text("b"), std::nullopt}, {Text("c"), std::nullopt}};
    LLMRequest req;
    auto st = m.GenerateContent(ctx, &req, true);
    for (int stopAfter = 1; stopAfter <= 3; ++stopAfter) {
      int seen = 0;
      st.value()([&](LLMResponseStream::Elem, Err) { return ++seen < stopAfter; });
      CHECK(seen == stopAfter);
    }
    CHECK(Collect(st.value()).size() == 3);
  }
  CHECK_EXIT("llm_request_response_test");
}

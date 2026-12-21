// Unit ub30ffd1448, module LlmModelInterface (llm.go): one group per sentence
// of the module's "Source semantics".
#include <string>
#include "check.h"
#include "moonds/adk/llm.h"
using namespace moonds::adk;
using moonds::genai::Content;

struct ScriptedModel : Model {
  std::vector<std::pair<std::shared_ptr<LLMResponse>, Err>> script;
  LLMRequest* seen = nullptr;
  bool seenStream = false;
  std::string Name() const override { return "scripted"; }
  Result<LLMResponseStream> GenerateContent(Context& ctx, LLMRequest* req, bool stream) override {
    if (ctx.cancelled) return Result<LLMResponseStream>::Fail(moonds::GoError{"context canceled"});
    seen = req;
    seenStream = stream;
    return Result<LLMResponseStream>::Ok(LLMResponseStream::FromPairs(script));
  }
};

static std::shared_ptr<LLMResponse> R(std::string text, bool partial = false, bool turnComplete = false) {
  auto r = std::make_shared<LLMResponse>();
  r->Content = std::make_shared<Content>(Content{"model", {std::move(text)}});
  r->Partial = partial;
  r->TurnComplete = turnComplete;
  return r;
}

int main() {
  Context ctx{false};
  // 1. GenerateContent(ctx, req, stream) yields (response, error) items.
  {
    ScriptedModel m;
    m.script = {{R("a"), std::nullopt}, {nullptr, MakeErr("quota")}, {R("b"), std::nullopt}};
    LLMRequest req;
    req.Model = &m;
    auto s = m.GenerateContent(ctx, &req, true);
    CHECK(s.ok() && m.seen == &req && m.seenStream);
    auto got = Collect(s.value());
    CHECK(got.size() == 1 && got[0]->Content->parts[0] == "a");
    Context dead{true};
    CHECK(!m.GenerateContent(dead, &req, false).ok());
  }
  // 2. AppendInstructions / AppendTools panic "unimplemented" for every input.
  {
    LLMRequest req;
    CHECK_PANICS(req.AppendInstructions({}), "unimplemented");
    CHECK_PANICS(req.AppendInstructions({"be brief"}), "unimplemented");
    CHECK_PANICS(req.AppendTools({}), "unimplemented");
    CHECK_PANICS(req.AppendTools({nullptr}), "unimplemented");
    CHECK(req.Contents.empty() && !req.GenerateConfig);
  }
  // 3. LLMResponse carries the FIRST candidate, if any.
  {
    auto r = LLMResponse::FromCandidates({Content{"model", {"first"}}, Content{"model", {"second"}}});
    CHECK(r.Content && r.Content->parts[0] == "first");
    CHECK(!LLMResponse::FromCandidates({}).Content);
    CHECK(!r.IsError() && !r.Partial && !r.TurnComplete && !r.Interrupted);
  }
  // 4. Partial (streaming + plain text), TurnComplete (streaming, ends the
  //    turn), Interrupted.
  {
    auto plain = [](const Content* c) { return c && !c->parts.empty() && c->parts[0].rfind("call:", 0) != 0; };
    CHECK(R("x", true)->FlagsWellFormed(plain, true));
    CHECK(!R("x", true)->FlagsWellFormed(plain, false));
    CHECK(!R("call:f", true)->FlagsWellFormed(plain, true));
    CHECK(R("x", false, true)->FlagsWellFormed(plain, true) && !R("x", false, true)->FlagsWellFormed(plain, false));
    CHECK(LLMResponse{}.FlagsWellFormed(plain, false) && LLMResponse{}.FlagsWellFormed(plain, true));
    auto s = LLMResponseStream::FromPairs(
        {{R("He", true), std::nullopt}, {R("llo", true), std::nullopt}, {R("", false, true), std::nullopt},
         {R("next turn"), std::nullopt}});
    auto [turn, err] = Turn(s);
    CHECK(!err && turn.size() == 3 && turn.back()->TurnComplete);
    auto cut = LLMResponseStream::FromPairs({{R("a", true), std::nullopt}, {nullptr, MakeErr("reset")}});
    auto t2 = Turn(cut);
    CHECK(t2.first.size() == 1 && t2.second == MakeErr("reset"));
    LLMResponse intr;
    intr.Interrupted = true;
    CHECK(intr.Interrupted && !LLMResponse{}.Interrupted);
  }
  // 5. ErrorCode / ErrorMessage describe a failed generation.
  {
    LLMResponse ok;
    CHECK(!ok.IsError());
    LLMResponse code;
    code.ErrorCode = 429;
    CHECK(code.IsError());
    LLMResponse msg;
    msg.ErrorMessage = "SAFETY";
    CHECK(msg.IsError());
  }
  CHECK_EXIT("adk_llm_model_test");
}

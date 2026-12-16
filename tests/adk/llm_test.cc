#include <string>
#include "moonds/adk/llm.h"
#include "check.h"
using namespace moonds::adk;
namespace genai = moonds::genai;

struct EchoModel : Model {
  std::string Name() const override { return "echo"; }
  Result<LLMResponseStream> GenerateContent(Context& ctx, LLMRequest* req, bool stream) override {
    if (ctx.cancelled) return Result<LLMResponseStream>::Fail(moonds::GoError{"canceled"});
    std::vector<std::pair<LLMResponseStream::Elem, Err>> out;
    for (auto& c : req->Contents) {
      auto r = std::make_shared<LLMResponse>(LLMResponse::FromCandidates({c}));
      r->Partial = stream;
      out.emplace_back(r, std::nullopt);
    }
    return Result<LLMResponseStream>::Ok(LLMResponseStream::FromPairs(std::move(out)));
  }
};

int main() {
  // Zero request.
  LLMRequest z;
  CHECK(z.Model == nullptr && z.Contents.empty() && !z.GenerateConfig);
  // Append methods panic for every argument list, including empty.
  CHECK_PANICS(z.AppendInstructions({}), "unimplemented");
  CHECK_PANICS(z.AppendInstructions({"be brief", "be kind"}), "unimplemented");
  CHECK_PANICS(z.AppendTools({}), "unimplemented");
  CHECK(z.Contents.empty());  // never modified
  // Model: stream xor error, both flags.
  EchoModel m;
  LLMRequest req;
  req.Model = &m;
  req.Contents = {genai::Content{"user", {"a"}}, genai::Content{"user", {"b"}}};
  Context live, dead{true};
  for (bool st : {false, true}) {
    auto ok = m.GenerateContent(live, &req, st);
    CHECK(ok.ok() && !ok.error());
    auto got = Collect(ok.value());
    CHECK(got.size() == 2 && got[1]->Content->parts[0] == "b" && got[0]->Partial == st);
    auto bad = m.GenerateContent(dead, &req, st);
    CHECK(!bad.ok() && bad.error()->msg == "canceled");
  }
  // Collect stops at first error: a prefix.
  auto r1 = std::make_shared<LLMResponse>();
  auto s = LLMResponseStream::FromPairs({{r1, std::nullopt}, {nullptr, MakeErr("x")}, {r1, std::nullopt}});
  CHECK(Collect(s).size() == 1);
  CHECK(Collect(LLMResponseStream()).empty());
  // First candidate.
  auto fc = LLMResponse::FromCandidates({genai::Content{"model", {"first"}}, genai::Content{"model", {"second"}}});
  CHECK(fc.Content && fc.Content->parts[0] == "first");
  CHECK(!LLMResponse::FromCandidates({}).Content);
  // Zero response flags and error.
  LLMResponse zr;
  CHECK(!zr.Interrupted && !zr.Partial && !zr.TurnComplete && !zr.IsError());
  LLMResponse e1; e1.ErrorCode = 429; CHECK(e1.IsError());
  LLMResponse e2; e2.ErrorMessage = "quota"; CHECK(e2.IsError());
  // Streaming flag well-formedness.
  auto plain = [](const genai::Content* c) { return c != nullptr; };
  CHECK(zr.FlagsWellFormed(plain, false) && zr.FlagsWellFormed(plain, true));
  LLMResponse p; p.Partial = true;
  CHECK(!p.FlagsWellFormed(plain, false));
  CHECK(!p.FlagsWellFormed(plain, true));  // no plain-text content
  p.Content = std::make_shared<genai::Content>();
  CHECK(p.FlagsWellFormed(plain, true));
  LLMResponse tc; tc.TurnComplete = true;
  CHECK(!tc.FlagsWellFormed(plain, false) && tc.FlagsWellFormed(plain, true));
  CHECK_EXIT("adk_llm_test");
}

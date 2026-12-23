// Unit u32558a27b2, module GeminiContentStream (model/genai.go): one group per
// sentence of the module's "Source semantics".
#include <string>
#include <vector>
#include "check.h"
#include "genai_fake_transport.h"
#include "moonds/adk/model/genai.h"

using namespace moonds::adk;
using moonds::adk::model::GeminiModel;
using moonds::adk::model::NewGeminiModel;
using Pairs = std::vector<std::pair<std::shared_ptr<LLMResponse>, Err>>;

static Pairs Run(GeminiModel& m, bool stream, int acceptN = 1 << 30) {
  Context ctx{false};
  LLMRequest req;
  req.Contents = {moonds::genai::Content{"user", {"hi"}}};
  auto s = m.GenerateContent(ctx, &req, stream);
  Pairs got;
  if (!s.ok()) return got;
  s.value()([&](std::shared_ptr<LLMResponse> r, Err e) {
    got.emplace_back(r, e);
    return static_cast<int>(got.size()) < acceptN;
  });
  return got;
}

static std::string Text(const std::shared_ptr<LLMResponse>& r) {
  return r && r->Content && !r->Content->parts.empty() ? r->Content->parts[0] : "";
}

int main() {
  Context ctx{false};
  auto wire = std::make_shared<FakeWire>();

  // 1. NewGeminiModel fails exactly when the client constructor fails; otherwise
  //    the model stores the client and the given model name. Name() returns it.
  {
    auto bad = FakeConfig(wire, "");
    auto e = NewGeminiModel(ctx, "gemini-2.0-flash", &bad);
    CHECK(!e.ok() && e.error()->msg == "api key is required for Google AI backend");
    auto none = NewGeminiModel(ctx, "gemini-2.0-flash", nullptr);
    CHECK(!none.ok() && none.error()->msg == "api key is required for Google AI backend");
    Context dead{true};
    auto good = FakeConfig(wire);
    auto c = NewGeminiModel(dead, "m", &good);
    CHECK(!c.ok() && c.error()->msg == "context canceled");
    auto ok = NewGeminiModel(ctx, "gemini-2.0-flash", &good);
    CHECK(ok.ok() && ok.value()->client() != nullptr);
    CHECK(ok.value()->Name() == "gemini-2.0-flash");
    Model* asModel = ok.value().get();
    CHECK(asModel->Name() == "gemini-2.0-flash");
  }

  // 2. With no client, the stream yields one error "model uninitialized" and stops,
  //    in both modes.
  for (bool stream : {true, false}) {
    GeminiModel m(nullptr, "x");
    auto got = Run(m, stream);
    CHECK(got.size() == 1 && !got[0].first && got[0].second && got[0].second->msg == "model uninitialized");
  }

  auto cfg = FakeConfig(wire);
  auto m = NewGeminiModel(ctx, "gemini-2.0-flash", &cfg).value();

  // 3a. Streaming: upstream items are forwarded in order, with the request's
  //     model name and contents; the request is sent when the stream is ranged.
  {
    wire->seen.clear();
    wire->script = {{Chunk("Par"), std::nullopt}, {Chunk("is"), std::nullopt}, {Chunk(".", "STOP"), std::nullopt}};
    LLMRequest req;
    req.Contents = {moonds::genai::Content{"user", {"q"}}};
    auto s = m->GenerateContent(ctx, &req, true);
    CHECK(s.ok() && wire->seen.empty());
    auto got = Collect(s.value());
    CHECK(wire->seen.size() == 1 && wire->seen[0].stream && wire->seen[0].model == "gemini-2.0-flash");
    CHECK(wire->seen[0].contents.size() == 1 && wire->seen[0].contents[0].parts[0] == "q");
    CHECK(got.size() == 3 && Text(got[0]) == "Par" && Text(got[1]) == "is" && Text(got[2]) == ".");
  }
  // 3b. An upstream error is yielded and ends the stream.
  {
    wire->script = {{Chunk("a"), std::nullopt}, {nullptr, MakeErr("quota exceeded")}, {Chunk("b"), std::nullopt}};
    auto got = Run(*m, true);
    CHECK(got.size() == 2 && Text(got[0].first) == "a" && got[1].second && got[1].second->msg == "quota exceeded");
  }
  // 3c. A response with no candidates yields "empty response" and ends the stream.
  {
    wire->script = {{Chunk("a"), std::nullopt}, {Chunk("z", "", 0), std::nullopt}, {Chunk("b"), std::nullopt}};
    auto got = Run(*m, true);
    CHECK(got.size() == 2 && got[1].second && got[1].second->msg == "empty response" && !got[1].first);
  }
  // 3d. Otherwise the first candidate is yielded with TurnComplete = (FinishReason != ""),
  //     Partial = !TurnComplete, Interrupted = false; content and grounding copied.
  {
    wire->script = {{Chunk("x", "", 2), std::nullopt}, {Chunk("y", "MAX_TOKENS", 2), std::nullopt}};
    auto got = Run(*m, true);
    CHECK(got.size() == 2);
    CHECK(Text(got[0].first) == "x" && got[0].first->Partial && !got[0].first->TurnComplete);
    CHECK(Text(got[1].first) == "y" && !got[1].first->Partial && got[1].first->TurnComplete);
    for (auto& p : got) {
      CHECK(!p.second && !p.first->Interrupted && p.first->Partial == !p.first->TurnComplete);
      CHECK(p.first->GroundingMetadata && p.first->GroundingMetadata->web_search_queries[0] == "q:" + Text(p.first));
    }
  }
  // 3e. When yield returns false the stream stops: never more items than upstream.
  {
    wire->script = {{Chunk("1"), std::nullopt}, {Chunk("2"), std::nullopt}, {Chunk("3", "STOP"), std::nullopt}};
    auto got = Run(*m, true, 1);
    CHECK(got.size() == 1 && Text(got[0].first) == "1");
    got = Run(*m, true, 2);
    CHECK(got.size() == 2 && Text(got[1].first) == "2");
  }

  // 4. Unary: exactly one item — the error, "empty response", or the first
  //    candidate with Partial = TurnComplete = Interrupted = false.
  {
    wire->seen.clear();
    wire->script = {{nullptr, MakeErr("permission denied")}};
    auto got = Run(*m, false);
    CHECK(got.size() == 1 && got[0].second && got[0].second->msg == "permission denied");
    CHECK(wire->seen.size() == 1 && !wire->seen[0].stream);
    wire->script = {{Chunk("z", "", 0), std::nullopt}};
    got = Run(*m, false);
    CHECK(got.size() == 1 && got[0].second && got[0].second->msg == "empty response");
    wire->script = {{Chunk("Paris", "STOP", 2), std::nullopt}, {Chunk("ignored"), std::nullopt}};
    got = Run(*m, false);
    CHECK(got.size() == 1 && !got[0].second && Text(got[0].first) == "Paris");
    CHECK(!got[0].first->Partial && !got[0].first->TurnComplete && !got[0].first->Interrupted);
    CHECK(got[0].first->GroundingMetadata != nullptr);
    // independent of what yield returns
    got = Run(*m, false, 0);
    CHECK(got.size() == 1);
  }
  CHECK_EXIT("gemini_content_stream_test");
}

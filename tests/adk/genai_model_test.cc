// Unit u32558a27b2, module GenaiModelTest (model/genai_test.go):
// TestNewGeminiModel and its readResponse helper, one group per sentence of
// the module's "Source semantics".
//
// The live test needs -manual on the command line and a transport to the
// Gemini endpoint; this build links none, so under -manual it reports that
// and fails rather than pretending. Without -manual it is skipped. The same
// test body is also run against the in-process wire so every branch runs.
#include <algorithm>
#include <cctype>
#include <cstring>
#include <string>
#include <vector>
#include "check.h"
#include "genai_fake_transport.h"
#include "moonds/adk/model/genai.h"

using namespace moonds::adk;
using moonds::adk::model::NewGeminiModel;

enum class Outcome { Skipped, Passed, Failed };
struct TestResult {
  Outcome outcome;
  std::string reason;
};

// readResponse: accumulates Content.Parts[0].Text of every item; a stream
// error, or an item with no parts, is returned at once.
static Result<std::string> readResponse(const LLMResponseStream& s) {
  std::string answer;
  Err failure;
  s([&](std::shared_ptr<LLMResponse> r, Err e) {
    if (e) {
      failure = std::move(e);
      return false;
    }
    if (!r || !r->Content || r->Content->parts.empty()) {
      failure = MakeErr("encountered an empty response");
      return false;
    }
    answer += r->Content->parts[0];
    return true;
  });
  if (failure) return Result<std::string>::Fail(*failure);
  return Result<std::string>::Ok(answer);
}

static std::string Lower(std::string s) {
  std::transform(s.begin(), s.end(), s.begin(), [](unsigned char c) { return static_cast<char>(std::tolower(c)); });
  return s;
}

// TestNewGeminiModel for one mode.
static TestResult runTest(bool manual, const std::string& modelName, const moonds::genai::ClientConfig* cfg,
                          bool stream) {
  if (!manual) return {Outcome::Skipped, "skipping: needs -manual"};
  Context ctx{false};
  auto m = NewGeminiModel(ctx, modelName, cfg);
  if (!m.ok()) return {Outcome::Failed, "NewGeminiModel: " + m.error()->msg};
  if (m.value()->Name() != modelName)
    return {Outcome::Failed, "Name() = " + m.value()->Name() + ", want " + modelName};
  LLMRequest req;
  req.Contents = {moonds::genai::Content{"user", {"What is the capital of France? One word."}}};
  auto s = m.value()->GenerateContent(ctx, &req, stream);
  if (!s.ok()) return {Outcome::Failed, s.error()->msg};
  auto ans = readResponse(s.value());
  if (!ans.ok()) return {Outcome::Failed, ans.error()->msg};
  if (Lower(ans.value()).find("paris") == std::string::npos)
    return {Outcome::Failed, "answer does not mention paris"};
  return {Outcome::Passed, ""};
}

static LLMResponseStream Items(std::vector<std::pair<std::vector<std::string>, std::string>> items) {
  std::vector<std::pair<LLMResponseStream::Elem, Err>> pairs;
  for (auto& it : items) {
    if (!it.second.empty()) {
      pairs.emplace_back(nullptr, MakeErr(it.second));
      continue;
    }
    auto r = std::make_shared<LLMResponse>();
    r->Content = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"model", it.first});
    pairs.emplace_back(r, std::nullopt);
  }
  return LLMResponseStream::FromPairs(std::move(pairs));
}

int main(int argc, char** argv) {
  bool manual = false;
  for (int i = 1; i < argc; ++i)
    if (std::strcmp(argv[i], "-manual") == 0 || std::strcmp(argv[i], "--manual") == 0) manual = true;

  // 1. Without -manual the test is skipped: no request reaches the wire.
  {
    auto wire = std::make_shared<FakeWire>();
    auto cfg = FakeConfig(wire);
    for (bool stream : {false, true}) {
      auto r = runTest(false, "gemini-2.0-flash", &cfg, stream);
      CHECK(r.outcome == Outcome::Skipped);
    }
    CHECK(wire->seen.empty());
  }

  // 2. m.Name() must equal the name passed to NewGeminiModel (and the request
  //    goes out under that name).
  {
    auto wire = std::make_shared<FakeWire>();
    wire->script = {{Chunk("Paris", "STOP"), std::nullopt}};
    auto cfg = FakeConfig(wire);
    auto r = runTest(true, "gemini-2.0-flash", &cfg, false);
    CHECK(r.outcome == Outcome::Passed);
    CHECK(wire->seen.size() == 1 && wire->seen[0].model == "gemini-2.0-flash");
  }

  // 3. readResponse accumulates Parts[0].Text of each non-error item; empty
  //    parts or a stream error are returned immediately.
  {
    auto a = readResponse(Items({{{"Pa"}, ""}, {{"ris", "ignored"}, ""}}));
    CHECK(a.ok() && a.value() == "Paris");
    auto empty = readResponse(Items({}));
    CHECK(empty.ok() && empty.value().empty());
    auto noParts = readResponse(Items({{{"Pa"}, ""}, {{}, ""}, {{"ris"}, ""}}));
    CHECK(!noParts.ok() && noParts.error()->msg == "encountered an empty response");
    auto err = readResponse(Items({{{"Pa"}, ""}, {{}, "stream broke"}, {{"ris"}, ""}}));
    CHECK(!err.ok() && err.error()->msg == "stream broke");
  }

  // 4. Both unary and streaming modes are tested with the same question.
  {
    auto wire = std::make_shared<FakeWire>();
    wire->script = {{Chunk("Paris is"), std::nullopt}, {Chunk(" the capital.", "STOP"), std::nullopt}};
    auto cfg = FakeConfig(wire);
    std::vector<bool> modes = {false, true};
    for (bool stream : modes) CHECK(runTest(true, "gemini-2.0-flash", &cfg, stream).outcome == Outcome::Passed);
    CHECK(wire->seen.size() == 2 && !wire->seen[0].stream && wire->seen[1].stream);
    CHECK(wire->seen[0].contents[0].parts == wire->seen[1].contents[0].parts);
  }

  // 5. Acceptance is strings.Contains(lower(answer), "paris").
  {
    auto wire = std::make_shared<FakeWire>();
    auto cfg = FakeConfig(wire);
    wire->script = {{Chunk("PARIS"), std::nullopt}};
    CHECK(runTest(true, "m", &cfg, false).outcome == Outcome::Passed);
    wire->script = {{Chunk("Lyon"), std::nullopt}};
    auto r = runTest(true, "m", &cfg, false);
    CHECK(r.outcome == Outcome::Failed && r.reason == "answer does not mention paris");
    wire->script = {{nullptr, MakeErr("quota")}};
    r = runTest(true, "m", &cfg, true);
    CHECK(r.outcome == Outcome::Failed && r.reason == "quota");
  }

  // The live run: -manual against the real endpoint.
  if (manual) {
    moonds::genai::ClientConfig live;  // no transport to the endpoint in this build
    for (bool stream : {false, true}) {
      auto r = runTest(true, "gemini-2.0-flash", &live, stream);
      std::fprintf(stderr, "TestNewGeminiModel/stream=%d: %s\n", stream, r.reason.c_str());
      CHECK(r.outcome == Outcome::Passed);
    }
  } else {
    std::printf("TestNewGeminiModel (live): skipped, needs -manual\n");
  }
  CHECK_EXIT("genai_model_test");
}

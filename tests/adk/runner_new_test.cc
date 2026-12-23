// Unit uc77548bb9c, module Runner (runner/runner.go): New, resolveCompactionConfig,
// NewInMemory and RunOption. Every check drives the real function.
#include <any>
#include <chrono>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/runner/app_runner.h"
#include "moonds/adk/runner/runner_uc77.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
struct Plain : TreeAgent {
  explicit Plain(std::string n) : TreeAgent(std::move(n), "") {}
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStream{}); }
};
// A model that reports how many history parts it was asked to summarize.
struct EchoModel : Model {
  genai::GenerateContentConfig seen;
  std::string Name() const override { return "echo"; }
  Result<LLMResponseStream> GenerateContent(Context&, LLMRequest* req, bool) override {
    seen = *req->GenerateConfig;
    auto r = std::make_shared<LLMResponse>();
    r->Content = std::make_shared<genai::Content>(
        genai::Content{"model", {"summary of " + std::to_string(req->Contents.at(0).parts.size() - 1)}});
    return Result<LLMResponseStream>::Ok(LLMResponseStream::FromPairs({{r, std::nullopt}}));
  }
};
struct FixedSummarizer : Summarizer {
  Result<std::string> Summarize(Context&, const std::vector<std::shared_ptr<Event>>&) override {
    return Result<std::string>::Ok("fixed");
  }
};
std::shared_ptr<LLMAgent> Llm(Model* m, float temperature = 0) {
  LLMAgentConfig c;
  c.Name = "root";
  c.Model = m;
  auto a = LLMAgent::New(c);
  genai::GenerateContentConfig g;
  g.temperature = temperature;
  a->SetGenerateContentConfig(g);
  return a;
}
Config Base(Agent* a, SessionService* s) {
  Config c;
  c.AppName = "app";
  c.Agent = a;
  c.SessionService = s;
  return c;
}
}  // namespace

int main() {
  CounterUuidSource ids;
  InMemorySessionService mem(ids);
  Plain plain("root");

  // § New: required fields.
  {
    Config c;
    c.SessionService = &mem;
    auto r = New(c);
    CHECK(!r.ok() && r.error()->msg == "root agent is required");
  }
  {
    Config c;
    c.Agent = &plain;
    auto r = New(c);
    CHECK(!r.ok() && r.error()->msg == "session service is required");
  }
  // parentmap.New failure is wrapped.
  {
    auto root = std::make_shared<Plain>("root");
    root->AddSubAgent(std::make_shared<Plain>("dup"));
    root->AddSubAgent(std::make_shared<Plain>("dup"));
    auto r = New(Base(root.get(), &mem));
    CHECK(!r.ok() && r.error()->msg == "failed to create agent tree: duplicate agent name: \"dup\"");
  }
  // NewPluginManager failure is wrapped.
  {
    Config c = Base(&plain, &mem);
    c.PluginConfig.Plugins = {std::make_shared<Plugin>(Plugin{"p", {}, {}, {}}),
                              std::make_shared<Plugin>(Plugin{"p", {}, {}, {}})};
    auto r = New(c);
    CHECK(!r.ok() && r.error()->msg == "failed to create plugin manager: duplicate plugin name: \"p\"");
    c.PluginConfig.Plugins = {nullptr};
    CHECK(New(c).error()->msg == "failed to create plugin manager: plugin at index 0 is nil");
  }
  // resolveCompactionConfig failure is propagated unchanged by New.
  {
    CompactionConfig bad;
    Config c = Base(&plain, &mem);
    c.Compaction = &bad;
    auto r = New(c);
    CHECK(!r.ok() && r.error()->msg == "invalid Compaction: CompactionInterval must be positive");
  }
  // A good config builds a runner holding exactly what it was given.
  {
    auto arts = std::make_shared<InMemoryArtifactService>();
    Config c = Base(&plain, &mem);
    c.ArtifactService = arts;
    auto r = New(c);
    CHECK(r.ok());
    CHECK(r.value()->AppName() == "app" && r.value()->RootAgent() == &plain && r.value()->SessionService() == &mem);
    CHECK(r.value()->ArtifactService() == arts && !r.value()->MemoryService());
    CHECK(!r.value()->AutoCreateSession() && !r.value()->Compaction() && r.value()->Plugins()->Size() == 0);
    CHECK(r.value()->Parents().Size() == 1 && r.value()->Parents().ParentOf("root") == nullptr);
  }

  // § resolveCompactionConfig.
  CHECK(ResolveCompactionConfig(nullptr, &plain).ok() && !ResolveCompactionConfig(nullptr, &plain).value());
  {
    CompactionConfig c{nullptr, 3, 3};
    CHECK(ResolveCompactionConfig(&c, &plain).error()->msg ==
          "invalid Compaction: OverlapSize must be smaller than CompactionInterval");
  }
  {  // Summarizer already set: a copy is returned, caller's struct untouched.
    auto s = std::make_shared<FixedSummarizer>();
    CompactionConfig c{s, 4, 1};
    auto r = ResolveCompactionConfig(&c, &plain);
    CHECK(r.ok() && r.value().get() != &c && r.value()->Summarizer == s && r.value()->CompactionInterval == 4);
    r.value()->CompactionInterval = 99;
    CHECK(c.CompactionInterval == 4);
  }
  {  // No summarizer, non-LLM root.
    CompactionConfig c{nullptr, 4, 1};
    CHECK(ResolveCompactionConfig(&c, &plain).error()->msg ==
          "the Compaction config needs a Summarizer: root agent \"root\" is not an LLM agent, so no default "
          "model is available");
  }
  {  // No summarizer, LLM root without model.
    auto a = Llm(nullptr);
    CompactionConfig c{nullptr, 4, 1};
    CHECK(ResolveCompactionConfig(&c, a.get()).error()->msg ==
          "the Compaction config needs a Summarizer: root agent \"root\" has no model");
  }
  {  // No summarizer, LLM root with model: default LLMSummarizer, 60s, agent's gen config.
    EchoModel m;
    auto a = Llm(&m, 0.25f);
    CompactionConfig c{nullptr, 4, 1};
    auto r = ResolveCompactionConfig(&c, a.get());
    CHECK(r.ok() && r.value()->Summarizer && !c.Summarizer);
    auto* ls = dynamic_cast<LLMSummarizer*>(r.value()->Summarizer.get());
    CHECK(ls && ls->Config().Model == &m && ls->Config().Timeout == std::chrono::seconds(60));
    CHECK(ls && ls->Config().GenerateContentConfig.temperature == 0.25f);
    Context ctx;
    auto e = std::make_shared<Event>();
    e->Author = "u";
    e->LLMResponse = std::make_shared<LLMResponse>();
    e->LLMResponse->Content = std::make_shared<genai::Content>(genai::Content{"user", {"hi", "there"}});
    auto sum = ls->Summarize(ctx, {e});
    CHECK(sum.ok() && sum.value() == "summary of 2" && m.seen.temperature == 0.25f);
    // Fail-fast: New with this config succeeds and carries the resolved copy.
    Config rc = Base(a.get(), &mem);
    rc.Compaction = &c;
    auto run = New(rc);
    CHECK(run.ok() && run.value()->Compaction() && run.value()->Compaction()->Summarizer);
  }
  {  // Summarizer creation failure.
    CHECK(!NewLLMSummarizer(LLMSummarizerConfig{nullptr, {}, kDefaultSummarizerTimeout}).ok());
    EchoModel m;
    CHECK(NewLLMSummarizer(LLMSummarizerConfig{&m, {}, std::chrono::seconds(0)}).error()->msg ==
          "timeout must be positive");
  }

  // § NewInMemory.
  {
    auto r = NewInMemory("dev", std::make_shared<Plain>("root"));
    CHECK(r.ok());
    auto& run = *r.value();
    CHECK(dynamic_cast<InMemorySessionService*>(run.SessionService()) != nullptr);
    CHECK(dynamic_cast<InMemoryArtifactService*>(run.ArtifactService().get()) != nullptr);
    CHECK(dynamic_cast<InMemoryMemoryService*>(run.MemoryService().get()) != nullptr);
    CHECK(run.AutoCreateSession() && run.Plugins()->Size() == 0 && !run.Compaction());
    Context ctx;
    auto s = run.SessionService()->Create(ctx, SessionCreateRequest{"dev", "u", "", std::nullopt});
    CHECK(s.ok());
    auto v = run.ArtifactService()->Save("dev", "u", s.value()->ID, "f", "a");
    CHECK(v.ok() && v.value() == 0 && run.ArtifactService()->Save("dev", "u", s.value()->ID, "f", "b").value() == 1);
    CHECK(run.ArtifactService()->Load("dev", "u", s.value()->ID, "f").value() == "b");
    auto ev = std::make_shared<Event>();
    ev->ID = "e1";
    ev->Author = "root";
    CHECK(!run.MemoryService()->AddSession(*s.value(), {ev}));
    CHECK(run.MemoryService()->Search("dev", "u", "root").value() == std::vector<std::string>{"e1"});
    CHECK(!NewInMemory("dev", nullptr).ok());
  }

  // § RunOption: fields set, applied in order (a later option wins).
  {
    std::map<std::string, std::any> d1{{"k", std::any(1)}}, d2{{"k", std::any(2)}};
    auto o = ApplyRunOptions({WithStateDelta(d1), WithYieldUserMessage(), WithStateDelta(d2)});
    CHECK(o.yieldUserMessage && std::any_cast<int>(o.stateDelta.at("k")) == 2);
    CHECK(!ApplyRunOptions({}).yieldUserMessage);
  }
  CHECK_EXIT("adk_runner_new_test");
}

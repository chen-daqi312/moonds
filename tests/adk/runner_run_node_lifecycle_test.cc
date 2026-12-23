// Unit uc77548bb9c, module RunnerRunNode (runner/run_node.go): the invocation
// lifecycle and the compaction hook, driven through RunNode end to end.
#include <any>
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/runner/run_node.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
// Yields one event per script entry; an entry "!x" yields an error x.
struct Scripted : TreeAgent {
  std::vector<std::string> script;
  int runs = 0;
  std::shared_ptr<genai::Content> got;
  Scripted(std::string n, std::vector<std::string> s) : TreeAgent(std::move(n), ""), script(std::move(s)) {}
  Result<EventStream> Run(Context&, InvocationContext* ic) override {
    ++runs;
    got = ic->UserContent;
    std::vector<std::pair<std::shared_ptr<Event>, Err>> out;
    for (const auto& t : script) {
      if (t[0] == '!') {
        out.push_back({nullptr, MakeErr(t.substr(1))});
        continue;
      }
      auto e = std::make_shared<Event>();
      e->ID = t;
      out.push_back({e, std::nullopt});
    }
    return Result<EventStream>::Ok(EventStreamOf(out));
  }
};
struct CountingSummarizer : Summarizer {
  int calls = 0;
  std::vector<std::size_t> sizes;
  Result<std::string> Summarize(Context&, const std::vector<std::shared_ptr<Event>>& evs) override {
    ++calls;
    sizes.push_back(evs.size());
    return Result<std::string>::Ok("S" + std::to_string(calls));
  }
};
struct World {
  CounterUuidSource ids;
  InMemorySessionService mem{ids};
  Context ctx;
  std::shared_ptr<Session> s;
  World() { s = mem.Create(ctx, SessionCreateRequest{"app", "u", "", std::nullopt}).value(); }
  std::vector<std::shared_ptr<Event>> Events() { return mem.Events("app", "u", s->ID); }
  RunNodeRequest Req(Agent* a, std::shared_ptr<CompactionConfig> c, std::string msg = "hi") {
    RunNodeRequest r;
    r.Agent = a;
    r.Session = s;
    r.History = [this] { return Events(); };
    r.Compaction = std::move(c);
    if (!msg.empty()) r.Message = std::make_shared<genai::Content>(genai::Content{"user", {msg}});
    r.Ids = &ids;
    return r;
  }
};
std::vector<std::string> Labels(const EventStream& st, int stopAfter = -1) {
  std::vector<std::string> got;
  st([&](std::shared_ptr<Event> e, Err err) {
    got.push_back(err ? "err:" + err->msg : e->Author + ":" + e->ID.substr(0, 1));
    return stopAfter < 0 || static_cast<int>(got.size()) < stopAfter;
  });
  return got;
}
std::shared_ptr<CompactionConfig> Every(std::shared_ptr<Summarizer> s, int n, int overlap = 0) {
  return std::make_shared<CompactionConfig>(CompactionConfig{std::move(s), n, overlap});
}
std::size_t Count(const std::vector<std::shared_ptr<Event>>& evs, const std::string& author) {
  std::size_t n = 0;
  for (const auto& e : evs) n += e->Author == author;
  return n;
}
}  // namespace

int main() {
  // § buildRunnerNode / isLlmAgent / single-node workflow.
  CHECK(BuildAgentNode(nullptr).error()->msg == "node runtime: agent cannot be nil");
  {
    Context ctx;
    CHECK(RunNode(ctx, RunNodeRequest{}).error()->msg == "node runtime: agent cannot be nil");
    Scripted a("a", {});
    auto wf = NewSingleNodeWorkflow(BuildAgentNode(&a).value(), true);
    CHECK(wf.Edges.size() == 1 && wf.Edges[0].first == "START" && wf.Edges[0].second == "a");
    CHECK(StampedNodeName(wf) == "a" && StampedNodeName(NewSingleNodeWorkflow(wf.Node, false)) == "runner/a");
    auto llm = LLMAgent::New(LLMAgentConfig{"l", "", nullptr, "", {}, {}, false, false});
    CHECK(IsLlmAgent(llm.get()) && !IsLlmAgent(&a));
  }
  // Normal invocation: user message then agent events stored; compaction once.
  {
    World w;
    Scripted a("a", {"x1", "x2"});
    auto sum = std::make_shared<CountingSummarizer>();
    auto trace = std::make_shared<RunNodeTrace>();
    auto st = RunNode(w.ctx, w.Req(&a, Every(sum, 1)), trace);
    CHECK(st.ok() && w.Events().empty());  // lazy: nothing before ranging
    CHECK(Labels(st.value()) == std::vector<std::string>({"a:x", "a:x"}));
    auto evs = w.Events();
    CHECK(evs.size() == 4 && evs[0]->Author == "user" && evs[3]->Author == CompactionAuthor());
    CHECK(evs[1]->InvocationID == trace->InvocationID && evs[3]->InvocationID == trace->InvocationID);
    CHECK(evs[3]->LLMResponse->Content->parts == std::vector<std::string>{"S1"});
    CHECK(sum->calls == 1 && sum->sizes == std::vector<std::size_t>{3});
    CHECK(trace->Runtime && trace->Runtime->Summaries() == 1 && trace->CompactAttempts == 1);
    CHECK(a.got && a.got->parts == std::vector<std::string>{"hi"});
  }
  // yieldUserMessage yields the user event first; without it, it is not yielded.
  {
    World w;
    Scripted a("a", {"x"});
    CHECK(Labels(RunNode(w.ctx, w.Req(&a, nullptr)).value()) == std::vector<std::string>({"a:x"}));
    World w2;
    auto r2 = w2.Req(&a, nullptr);
    r2.Options = ApplyRunOptions({WithYieldUserMessage()});
    auto got = Labels(RunNode(w2.ctx, r2).value());
    CHECK(got.size() == 2 && got[0].rfind("user:", 0) == 0 && got[1] == "a:x");
  }
  // A failed invocation is not compacted, but the hook still ran once.
  {
    World w;
    Scripted a("a", {"x", "!boom"});
    auto sum = std::make_shared<CountingSummarizer>();
    auto trace = std::make_shared<RunNodeTrace>();
    auto got = Labels(RunNode(w.ctx, w.Req(&a, Every(sum, 1)), trace).value());
    CHECK(got == std::vector<std::string>({"a:x", "err:boom"}));
    CHECK(trace->InvocationFailed && trace->CompactAttempts == 1 && sum->calls == 0);
    CHECK(Count(w.Events(), CompactionAuthor()) == 0);
  }
  // Consumer stops early: the deferred hook still compacts, exactly once.
  {
    World w;
    Scripted a("a", {"x", "y", "z"});
    auto sum = std::make_shared<CountingSummarizer>();
    auto trace = std::make_shared<RunNodeTrace>();
    auto got = Labels(RunNode(w.ctx, w.Req(&a, Every(sum, 1)), trace).value(), 1);
    CHECK(got.size() == 1 && sum->calls == 1 && trace->CompactAttempts == 1);
  }
  // Interval 2 with overlap 1: summaries on the 2nd and 4th invocation; the
  // 4th covers invocations 2..4 (interval + overlap = 3).
  {
    World w;
    Scripted a("a", {"x"});
    auto sum = std::make_shared<CountingSummarizer>();
    auto cfg = Every(sum, 2, 1);
    for (int i = 0; i < 4; ++i) Labels(RunNode(w.ctx, w.Req(&a, cfg)).value());
    CHECK(sum->calls == 2 && sum->sizes == std::vector<std::size_t>({4, 6}));
    CHECK(Count(w.Events(), CompactionAuthor()) == 2);
  }
  // on_user_message rewrites the stored message; before_run exits early and
  // the plugin manager is informed; the agent never runs.
  {
    World w;
    Scripted a("a", {"x"});
    int told = 0;
    PluginConfig pc;
    pc.Plugins = {std::make_shared<Plugin>(Plugin{
        "p",
        [](const genai::Content& c) { return std::make_shared<genai::Content>(genai::Content{c.role, {"rewritten"}}); },
        [] { return std::make_shared<genai::Content>(genai::Content{"model", {"blocked"}}); }, [&] { ++told; }})};
    auto pm = PluginManager::New(pc).value();
    auto r = w.Req(&a, nullptr);
    r.Plugins = pm.get();
    auto trace = std::make_shared<RunNodeTrace>();
    auto got = Labels(RunNode(w.ctx, r, trace).value());
    CHECK(got.size() == 1 && got[0].rfind("a:", 0) == 0);
    CHECK(a.runs == 0 && trace->EarlyExit && told == 1 && pm->EarlyExits() == 1 && trace->CompactAttempts == 1);
    CHECK(w.Events()[0]->LLMResponse->Content->parts == std::vector<std::string>{"rewritten"});
    CHECK(w.Events()[1]->LLMResponse->Content->parts == std::vector<std::string>{"blocked"});
  }
  // WithStateDelta reaches the session state through the user event.
  {
    World w;
    Scripted a("a", {});
    auto r = w.Req(&a, nullptr);
    r.Options = ApplyRunOptions({WithStateDelta({{"k", std::any(std::string("v"))}})});
    Labels(RunNode(w.ctx, r).value());
    auto v = w.mem.State("app", "u", w.s->ID).Get("k");
    CHECK(v && std::any_cast<std::string>(*v) == "v");
  }
  CHECK_EXIT("adk_runner_run_node_lifecycle_test");
}

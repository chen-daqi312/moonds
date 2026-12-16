#include <set>
#include <string>
#include "moonds/adk/agent.h"
#include "check.h"
using namespace moonds::adk;

struct EchoAgent : Agent {
  std::string Name() const override { return "echo"; }
  std::string Description() const override { return "echoes the user"; }
  Result<EventStream> Run(Context& ctx, InvocationContext* parent) override {
    if (ctx.cancelled) return Result<EventStream>::Fail(moonds::GoError{"canceled"});
    auto e = NewEvent(parent ? parent->InvocationID : "");
    e->Author = Name();
    return Result<EventStream>::Ok(EventStreamOf({{e, std::nullopt}}));
  }
};

static std::string Runtime(const char* a, const char* b) { return std::string(a) + b; }

int main() {
  EchoAgent ag;
  Context live, dead{true};
  InvocationContext parent;
  parent.InvocationID = "inv-9";
  auto ok = ag.Run(live, &parent);
  CHECK(ok.ok());
  auto d = Drain(ok.value());
  CHECK(d.first.size() == 1 && d.first[0]->InvocationID == "inv-9" && d.first[0]->Author == "echo");
  auto bad = ag.Run(dead, &parent);
  CHECK(!bad.ok() && bad.error()->msg == "canceled");
  CHECK(ag.Name() == "echo" && ag.Description() == "echoes the user");
  // InvocationContext zero value.
  InvocationContext z;
  CHECK(!z.EndInvocation && !z.Agent && !z.Session && !z.SessionService && !z.UserContent && !z.RunConfig &&
        z.InvocationID.empty() && z.Branch.empty());
  // Cancel panics for every argument.
  CHECK_PANICS(z.Cancel(std::nullopt), "unimplemented");
  CHECK_PANICS(z.Cancel(MakeErr("stop")), "unimplemented");
  // Intended end_invocation: sets the flag, keeps the rest, idempotent.
  parent.Branch = "root.a";
  auto ended = EndInvocationSpec(parent);
  CHECK(ended.EndInvocation && ended.InvocationID == "inv-9" && ended.Branch == "root.a");
  auto twice = EndInvocationSpec(ended);
  CHECK(twice.EndInvocation && twice.InvocationID == ended.InvocationID && twice.Branch == ended.Branch);
  CHECK(!parent.EndInvocation);
  // StreamingMode values, round trip, distinctness, zero.
  CHECK(StreamingModeNone.str() == "none" && StreamingModeSSE.str() == "sse" && StreamingModeBidi.str() == "bidi");
  for (auto k : {StreamingModeKind::kNone, StreamingModeKind::kSse, StreamingModeKind::kBidi})
    CHECK(ParseStreamingMode(ToGo(k)) == k);
  CHECK(StreamingModeNone != StreamingModeSSE && StreamingModeSSE != StreamingModeBidi);
  CHECK(!ParseStreamingMode(StreamingMode()) && !ParseStreamingMode(StreamingMode("SSE")));
  // Owning: a mode built from a runtime temporary outlives it (ASan-checked).
  StreamingMode rt(Runtime("bi", "di"));
  CHECK(rt == StreamingModeBidi && ParseStreamingMode(rt) == StreamingModeKind::kBidi);
  // AgentRunConfig zero value.
  AgentRunConfig c;
  CHECK(!c.SpeechConfig && !c.OutputAudioTranscriptionConfig && c.ResponseModalities.empty() &&
        c.StreamingMode.str().empty() && !c.SaveInputBlobsAsArtifacts && !c.SupportCFC && c.MaxLLMCalls == 0);
  CHECK(!ParseStreamingMode(c.StreamingMode));
  // NewInvocationID: 36 chars, fresh.
  std::set<std::string> seen;
  for (int i = 0; i < 1000; ++i) {
    auto id = NewInvocationID();
    CHECK(id.size() == 36 && id[8] == '-' && id[14] == '4');
    seen.insert(id);
  }
  CHECK(seen.size() == 1000);
  CounterUuidSource cs(41);
  auto a = NewInvocationID(cs), b = NewInvocationID(cs);
  CHECK(a != b && a.size() == 36 && cs.state() == 43);
  CounterUuidSource c1(5), c2(6);
  CHECK(NewInvocationID(c1) != NewInvocationID(c2));
  CHECK_EXIT("adk_agent_test");
}

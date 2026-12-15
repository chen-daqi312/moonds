// Checks the semantics stated in .einsteinOS/theory.md for
// AgentInvocationContext and RunnerEntryPoint, one block per theorem group.
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "moonds/agent/agent.h"
#include "moonds/runner.h"

using namespace moonds;
using namespace moonds::agent;

static int failures = 0;
#define CHECK(cond)                                                  \
  do {                                                               \
    if (!(cond)) {                                                   \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #cond); \
      ++failures;                                                    \
    }                                                                \
  } while (0)

namespace {

using Pair = std::pair<const event::Event*, const Error*>;

// Collects what a range loop with the given yield receives (theory: deliver).
template <class Yield>
std::vector<Pair> Drain(const EventSeq& seq, Yield y) {
  std::vector<Pair> got;
  seq([&](const event::Event* e, const Error* err) {
    got.emplace_back(e, err);
    return y(e, err);
  });
  return got;
}

const event::Event kE1{"e1", "a"}, kE2{"e2", "a"}, kE3{"e3", "b"};
const Error kErr{"boom"};

EventSeq Stream() {
  return iter::FromPairs<const event::Event*, const Error*>(
      {{&kE1, nullptr}, {&kE2, nullptr}, {nullptr, &kErr}, {&kE3, nullptr}});
}

class TreeAgent : public Agent {
 public:
  TreeAgent(std::string n, std::string d) : name_(std::move(n)), desc_(std::move(d)) {}
  void Add(TreeAgent* c) { c->parent_ = this; subs_.push_back(c); }
  std::string Name() const override { return name_; }
  std::string Description() const override { return desc_; }
  Agent* ParentAgent() const override { return parent_; }
  std::vector<Agent*> SubAgents() const override { return subs_; }
  EventSeq Run(InvocationContext* ctx) override {
    last_ctx = ctx;
    return Stream();
  }
  EventSeq RunLive(InvocationContextSeq ctxs) override {
    std::vector<std::pair<const event::Event*, const Error*>> out;
    ctxs([&](InvocationContext* c) {
      seen.push_back(c->InvocationID);
      return true;
    });
    out.push_back({&kE1, nullptr});
    return iter::FromPairs<const event::Event*, const Error*>(out);
  }
  InvocationContext* last_ctx = nullptr;
  std::vector<std::string> seen;

 private:
  std::string name_, desc_;
  Agent* parent_ = nullptr;
  std::vector<Agent*> subs_;
};

class EchoRunner : public Runner {
 public:
  std::string AppName() const override { return "moonds-app"; }
  EventSeq Run(const std::string& u, const std::string& s, std::shared_ptr<genai::Content> m,
               std::shared_ptr<RunConfig> c) override {
    calls.push_back(MakeSessionKey(u, s));
    last_msg = m;
    last_cfg = c;
    return Stream();
  }
  std::vector<SessionKey> calls;
  std::shared_ptr<genai::Content> last_msg;
  std::shared_ptr<RunConfig> last_cfg;
};

bool IsHex(char c) { return std::isxdigit(static_cast<unsigned char>(c)) != 0; }

}  // namespace

int main() {
  // StreamingMode: values, distinctness, string bijection.
  CHECK(StreamingModeNone.str() == "none");
  CHECK(StreamingModeSSE.str() == "sse");
  CHECK(StreamingModeBidi.str() == "bidi");
  CHECK(StreamingModeNone != StreamingModeSSE);
  CHECK(StreamingModeNone != StreamingModeBidi);
  CHECK(StreamingModeSSE != StreamingModeBidi);
  for (std::string s : {"", "none", "custom", "BIDI"}) {
    CHECK(std::string(StreamingMode(s)) == s);
    CHECK(StreamingMode(std::string(StreamingMode(s))) == StreamingMode(s));
  }

  // RunConfig zero value.
  RunConfig z{};
  CHECK(!z.SpeechConfig && !z.OutputAudioTranscriptionConfig);
  CHECK(z.ResponseModalities.empty());
  CHECK(!z.SaveInputBlobsAsArtifacts && !z.SupportCFC && z.MaxLLMCalls == 0);
  CHECK(z.StreamingMode.str().empty());
  CHECK(z.StreamingMode != StreamingModeNone && z.StreamingMode != StreamingModeSSE &&
        z.StreamingMode != StreamingModeBidi);

  // InvocationContext zero value and its six fields.
  InvocationContext ic{};
  CHECK(ic.InvocationID.empty() && ic.Branch.empty() && ic.Agent == nullptr);
  CHECK(!ic.EndInvocation && !ic.UserContent && !ic.RunConfig);

  // Agent tree: accessors, RootAgent walk, idempotence.
  TreeAgent root("root", "the root"), mid("mid", "middle"), leaf("leaf", "a leaf");
  root.Add(&mid);
  mid.Add(&leaf);
  CHECK(leaf.Name() == "leaf" && leaf.Description() == "a leaf");
  CHECK(root.ParentAgent() == nullptr && leaf.ParentAgent() == &mid);
  CHECK(root.SubAgents().size() == 1 && root.SubAgents()[0] == &mid);
  CHECK(root.RootAgent() == &root);                      // parentless: own root
  CHECK(leaf.RootAgent() == mid.RootAgent());            // same root as parent
  CHECK(leaf.RootAgent() == &root);
  CHECK(leaf.RootAgent()->RootAgent() == leaf.RootAgent());  // idempotent
  CHECK(leaf.RootAgent()->ParentAgent() == nullptr);

  // Run / deliver semantics.
  InvocationContext ctx{NewInvocationID(), "root.mid", &mid, false,
                        std::make_shared<genai::Content>(genai::Content{"user", {"hi"}}),
                        std::make_shared<RunConfig>()};
  ctx.RunConfig->StreamingMode = StreamingModeSSE;
  auto seq = mid.Run(&ctx);
  CHECK(mid.last_ctx == &ctx && ctx.Agent == &mid && ctx.UserContent->parts[0] == "hi");
  auto all = Drain(seq, [](auto, auto) { return true; });
  CHECK(all.size() == 4);  // never stops: whole stream
  CHECK(all[0].first == &kE1 && all[2].second == &kErr && all[3].first == &kE3);
  auto stop2 = Drain(seq, [n = 0](auto, auto) mutable { return ++n < 2; });
  CHECK(stop2.size() == 2 && stop2[1].first == &kE2);  // stopping pair delivered, nothing after
  auto stop1 = Drain(seq, [](auto, auto) { return false; });
  CHECK(stop1.size() == 1 && stop1[0].first == &kE1);
  auto empty = Drain(iter::FromPairs<const event::Event*, const Error*>({}),
                     [](auto, auto) { return true; });
  CHECK(empty.empty());

  // RunLive consumes a stream of contexts.
  InvocationContext c1{}, c2{};
  c1.InvocationID = "one";
  c2.InvocationID = "two";
  auto live = mid.RunLive(iter::FromList<InvocationContext*>({&c1, &c2}));
  CHECK((mid.seen == std::vector<std::string>{"one", "two"}));
  CHECK(Drain(live, [](auto, auto) { return true; }).size() == 1);

  // NewInvocationID: 36 chars, hyphens at 8/13/18/23, 32 hex digits, distinct.
  std::set<std::string> ids;
  for (int i = 0; i < 1000; ++i) {
    std::string id = NewInvocationID();
    CHECK(id.size() == 36);
    std::string digits;
    for (std::size_t k = 0; k < id.size(); ++k) {
      if (k == 8 || k == 13 || k == 18 || k == 23)
        CHECK(id[k] == '-');
      else {
        CHECK(IsHex(id[k]));
        digits.push_back(id[k]);
      }
    }
    CHECK(digits.size() == 32);
    CHECK(CanonicalUUID(digits) == id);  // decode(canonical(h)) = h
    CHECK(DecodeUUID(id) == digits);
    CHECK(id[14] == '4');                // version 4, as uuid.NewString
    ids.insert(id);
  }
  CHECK(ids.size() == 1000);
  CHECK(CanonicalUUID(std::string(32, 'a')) != CanonicalUUID(std::string(31, 'a') + "b"));
  {
    const std::string h = "0123456789abcdef0123456789abcdef";
    CHECK(CanonicalUUID(h) == "01234567-89ab-cdef-0123-456789abcdef");
    CHECK(DecodeUUID(CanonicalUUID(h)) == h);
    CHECK(DecodeUUID("") == "");
    CHECK(DecodeUUID("0123") == "0123");
  }

  // Runner: AppName, Run with nil message/config, key addressing, early stop.
  EchoRunner r;
  CHECK(r.AppName() == "moonds-app");
  auto rs = r.Run("u1", "s1", nullptr, nullptr);
  CHECK(!r.last_msg && !r.last_cfg);
  CHECK(Drain(rs, [](auto, auto) { return true; }).size() == 4);
  CHECK(Drain(rs, [](auto, auto) { return false; }).size() == 1);
  r.Run("u1", "s2", std::make_shared<genai::Content>(), std::make_shared<RunConfig>());
  CHECK(r.calls.size() == 2 && r.calls[0] != r.calls[1]);
  CHECK(r.last_msg && r.last_cfg && r.last_cfg->MaxLLMCalls == 0);
  CHECK(r.calls[0]==MakeSessionKey("u1","s1"));
  CHECK(r.calls[0].first=="u1"&&r.calls[0].second=="s1");
  CHECK(MakeSessionKey("a","bc")!=MakeSessionKey("ab","c"));
  CHECK(MakeSessionKey("","x")!=MakeSessionKey("x",""));

  if (failures) {
    std::fprintf(stderr, "%d check(s) failed\n", failures);
    return 1;
  }
  std::puts("agent_runner_test: all checks passed");
  return 0;
}

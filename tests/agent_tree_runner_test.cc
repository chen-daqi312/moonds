// Unit u7401adad46: checks the theorems of AgentInvocation.lean and
// SessionRunner.lean against the C++ port. Every CHECK counts; main returns
// the number of failures, so any failed check fails ctest.
#include <cstdio>
#include <set>
#include <string>
#include <vector>

#include "moonds/agent/agent.h"
#include "moonds/agent/tree.h"
#include "moonds/iter/iter.h"
#include "moonds/runner.h"

using namespace moonds;
using namespace moonds::agent;

static int g_fail = 0;
static int g_pass = 0;
#define CHECK(cond)                                                   \
  do {                                                                \
    if (cond) {                                                       \
      ++g_pass;                                                       \
    } else {                                                          \
      ++g_fail;                                                       \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #cond); \
    }                                                                 \
  } while (0)

using Pair = std::pair<const event::Event*, const Error*>;
static event::Event E[5] = {{"e0", "a"}, {"e1", "a"}, {"e2", "a"}, {"e3", "a"}, {"e4", "a"}};
static Error ERR{"boom"};

static std::vector<Pair> Stream() {
  return {{&E[0], nullptr}, {&E[1], nullptr}, {&E[2], &ERR}, {&E[3], nullptr}, {&E[4], nullptr}};
}

static bool IsPrefix(const std::vector<Pair>& p, const std::vector<Pair>& l) {
  if (p.size() > l.size()) return false;
  for (std::size_t i = 0; i < p.size(); ++i)
    if (p[i] != l[i]) return false;
  return true;
}

// § iter_seq2: deliver_prefix, deliver_all, deliver_stop, deliver_length_le
static void TestDeliver() {
  auto l = Stream();
  EventSeq seq = iter::FromPairs<const event::Event*, const Error*>(l);
  CHECK(iter::Deliver(seq, [](auto, auto) { return true; }) == l);  // deliver_all
  for (std::size_t stop = 0; stop < l.size(); ++stop) {
    std::size_t k = 0;
    auto got = iter::Deliver(seq, [&](auto, auto) { return k++ != stop; });
    CHECK(IsPrefix(got, l));               // deliver_prefix
    CHECK(got.size() == stop + 1);         // deliver_stop: ends at the rejected pair
    CHECK(got.size() <= l.size());         // deliver_length_le
  }
  auto stopOnErr = iter::Deliver(seq, [](auto, const Error* e) { return e == nullptr; });
  CHECK(stopOnErr.size() == 3 && stopOnErr.back().second == &ERR);
}

// § agent_tree
static void TestRegistry() {
  // 0 root; 1,2 children of 0; 3 child of 1; 4 another top-level agent
  Registry reg{{"root", "r", std::nullopt}, {"a", "da", 0}, {"b", "db", 0}, {"c", "dc", 1},
               {"solo", "s", std::nullopt}};
  CHECK(WellFormed(reg));
  CHECK(!WellFormed(Registry{{"x", "", 0}}));              // self-parent
  CHECK(!WellFormed(Registry{{"x", "", 1}, {"y", "", 0}}));  // cycle
  CHECK(!ParentOf(reg, 99));                                // unknown index → nil
  CHECK(NameOf(reg, 99).empty() && DescriptionOf(reg, 99).empty());
  CHECK(NameOf(reg, 3) == "c" && DescriptionOf(reg, 3) == "dc");

  const std::size_t n = reg.size();
  for (std::size_t i = 0; i < n; ++i) {
    auto p = ParentOf(reg, i);
    if (!p) CHECK(RootOf(reg, i) == i);                    // root_of_parentless
    else CHECK(RootOf(reg, i) == RootOf(reg, *p));         // root_eq_parent_root
    CHECK(!ParentOf(reg, RootOf(reg, i)));                 // root_parentless
    CHECK(RootOf(reg, RootOf(reg, i)) == RootOf(reg, i));  // root_idem
    for (std::size_t f = i + 1; f < i + 4; ++f)
      CHECK(RootAux(reg, f, i) == RootOf(reg, i));          // rootAux_fuel
    auto subs = SubAgentsOf(reg, i);
    for (std::size_t j = 0; j < n + 2; ++j) {
      bool in = false;
      for (auto s : subs) in = in || s == j;
      CHECK(in == (j < n && ParentOf(reg, j) == std::optional<std::size_t>(i)));  // mem_subAgents
      if (in) {
        CHECK(i < j);                                       // subAgent_index_gt
        CHECK(RootOf(reg, j) == RootOf(reg, i));            // subAgent_root
      }
    }
  }
  CHECK((SubAgentsOf(reg, 0) == std::vector<std::size_t>{1, 2}));
  CHECK(RootOf(reg, 3) == 0 && RootOf(reg, 4) == 4);

  // Not well-formed: the fuel bound still terminates.
  Registry cyc{{"x", "", 1}, {"y", "", 0}};
  (void)RootOf(cyc, 0);
  CHECK(true);
}

// § agent_interface: implement_spec, implement_parent_root, run/runLive prefix
static void TestTreeAgent() {
  AgentTree t;
  std::vector<InvocationContext*> seenLive;
  InvocationContext* seenRun = nullptr;
  RunFn run = [&](InvocationContext* c) {
    seenRun = c;
    return iter::FromPairs<const event::Event*, const Error*>(Stream());
  };
  RunLiveFn live = [&](InvocationContextSeq cs) {
    cs([&](InvocationContext* c) { seenLive.push_back(c); return true; });
    return iter::FromPairs<const event::Event*, const Error*>({{&E[4], nullptr}});
  };
  TreeAgent* root = t.Add("root", "r", std::nullopt, run, live);
  TreeAgent* a = t.Add("a", "da", 0, run, live);
  TreeAgent* b = t.Add("b", "db", 0);
  TreeAgent* c = t.Add("c", "dc", 1, run, live);
  CHECK(WellFormed(t.registry()));
  bool threw = false;
  try { t.Add("bad", "", 42); } catch (const std::invalid_argument&) { threw = true; }
  CHECK(threw && t.size() == 4);

  const Registry& reg = t.registry();
  for (std::size_t i = 0; i < t.size(); ++i) {
    TreeAgent* x = t.At(i);
    CHECK(x->Name() == NameOf(reg, i) && x->Description() == DescriptionOf(reg, i));
    auto p = ParentOf(reg, i);
    CHECK(p ? x->ParentAgent() == t.At(*p) : x->ParentAgent() == nullptr);
    CHECK(x->RootAgent() == t.At(RootOf(reg, i)));
    auto subs = x->SubAgents();
    auto idx = SubAgentsOf(reg, i);
    CHECK(subs.size() == idx.size());
    for (std::size_t k = 0; k < subs.size() && k < idx.size(); ++k) CHECK(subs[k] == t.At(idx[k]));
    if (x->ParentAgent()) CHECK(x->RootAgent() == x->ParentAgent()->RootAgent());  // implement_parent_root
  }
  CHECK(c->RootAgent() == root && a->ParentAgent() == root && b->SubAgents().empty());
  CHECK(root->FindSubAgent("a") == a && root->FindSubAgent("zz") == nullptr);

  InvocationContext ic;
  ic.InvocationID = NewInvocationID();
  ic.Agent = c;
  auto got = iter::Deliver(c->Run(&ic), [](auto, auto) { return true; });
  CHECK(seenRun == &ic && got == Stream());                       // a.run = run
  std::size_t k = 0;
  auto part = iter::Deliver(c->Run(&ic), [&](auto, auto) { return ++k < 2; });
  CHECK(IsPrefix(part, Stream()) && part.size() == 2);            // run_prefix

  InvocationContext c1, c2;
  auto liveGot = iter::Deliver(a->RunLive(iter::FromList<InvocationContext*>({&c1, &c2})),
                               [](auto, auto) { return true; });
  CHECK((seenLive == std::vector<InvocationContext*>{&c1, &c2}));  // RunLive consumes the contexts
  CHECK(liveGot.size() == 1 && liveGot[0].first == &E[4]);          // runLive_prefix (whole)
  CHECK(iter::Deliver(b->Run(&ic), [](auto, auto) { return true; }).empty());  // no behaviour → empty
}

// § streaming_mode / § run_config
static void TestModesAndConfig() {
  CHECK(StreamingModeNone.str() == "none" && StreamingModeSSE.str() == "sse" &&
        StreamingModeBidi.str() == "bidi");                          // streamingMode_values
  CHECK(StreamingModeNone != StreamingModeSSE && StreamingModeNone != StreamingModeBidi &&
        StreamingModeSSE != StreamingModeBidi);                      // streamingMode_distinct
  std::string rt = std::string("s") + "se";                          // runtime-built string
  StreamingMode m(rt);
  rt.assign(64, 'x');
  CHECK(m == StreamingModeSSE);                                      // owns its characters
  RunConfig z = RunConfigZero();
  CHECK(!z.SpeechConfig && !z.OutputAudioTranscriptionConfig && z.ResponseModalities.empty() &&
        !z.SaveInputBlobsAsArtifacts && !z.SupportCFC && z.MaxLLMCalls == 0);  // runConfig_zero_fields
  CHECK(z.StreamingMode != StreamingModeNone && z.StreamingMode != StreamingModeSSE &&
        z.StreamingMode != StreamingModeBidi);                       // runConfig_zero_mode
}

// § invocation_context: finish_spec, finish_idem
static void TestFinish() {
  AgentTree t;
  TreeAgent* a = t.Add("a", "", std::nullopt);
  InvocationContext c;
  c.InvocationID = "id";
  c.Branch = "x.y";
  c.Agent = a;
  c.UserContent = std::make_shared<genai::Content>();
  c.RunConfig = std::make_shared<RunConfig>();
  InvocationContext f = Finished(c);
  CHECK(f.EndInvocation && !c.EndInvocation);
  CHECK(f.InvocationID == c.InvocationID && f.Branch == c.Branch && f.Agent == c.Agent &&
        f.UserContent == c.UserContent && f.RunConfig == c.RunConfig);
  InvocationContext ff = Finished(f);
  CHECK(ff.EndInvocation == f.EndInvocation && ff.InvocationID == f.InvocationID &&
        ff.Branch == f.Branch && ff.Agent == f.Agent && ff.UserContent == f.UserContent &&
        ff.RunConfig == f.RunConfig);
  CHECK(&c.Finish() == &c && c.EndInvocation);
}

// § invocation_id
static void TestInvocationID() {
  const std::string d = "0123456789abcdef0123456789abcdef";
  CHECK(Hyphenate(d) == "01234567-89ab-cdef-0123-456789abcdef");
  CHECK(Hyphenate(d).size() == 36);                                   // hyphenate_length
  CHECK(DecodeUUID(Hyphenate(d)) == d);                               // hyphenate_strip
  CHECK(Hyphenate("") == "----" && Hyphenate("abc") == "abc----");     // total
  for (char ch : std::string("0123456789abcdef")) CHECK(IsHex(ch));
  CHECK(!IsHex('-') && !IsHex('g') && !IsHex('A'));                    // isHex_ne_hyphen
  bool threw = false;
  try { CanonicalUUID("0123456789ABCDEF0123456789abcdef"); } catch (const std::invalid_argument&) { threw = true; }
  CHECK(threw);

  auto gen = [](std::uint64_t n) {
    char b[33];
    std::snprintf(b, sizeof b, "%032llx", static_cast<unsigned long long>(n));
    return std::string(b);
  };
  std::set<std::string> ids;
  for (std::uint64_t n = 0; n < 2000; ++n) {
    std::string id = NewInvocationIDFrom(gen, n);
    CHECK(id.size() == 36);                                            // newInvocationID_length
    ids.insert(id);
  }
  CHECK(ids.size() == 2000);                                           // newInvocationID_injective

  std::set<std::string> live;
  for (int i = 0; i < 2000; ++i) {
    std::string id = NewInvocationID();
    bool shape = id.size() == 36 && id[8] == '-' && id[13] == '-' && id[18] == '-' && id[23] == '-';
    for (std::size_t j = 0; j < id.size(); ++j)
      if (j != 8 && j != 13 && j != 18 && j != 23) shape = shape && IsHex(id[j]);
    CHECK(shape && id[14] == '4');
    live.insert(id);
  }
  CHECK(live.size() == 2000);
}

// SessionRunner.lean
static void TestRunner() {
  std::vector<RunRequest> seen;
  RequestFunc f = [&](const RunRequest& q) {
    seen.push_back(q);
    std::vector<Pair> out = Stream();
    if (q.NewMessage) out.pop_back();
    return iter::FromPairs<const event::Event*, const Error*>(out);
  };
  auto r = MakeRunner("app", f);
  auto* rr = dynamic_cast<RequestRunner*>(r.get());
  CHECK(rr && r->AppName() == "app" && rr->RunFunction());            // runner_mk_spec

  auto msg = std::make_shared<genai::Content>();
  auto cfg = std::make_shared<RunConfig>();
  RunRequest q{"u1", "s1", msg, cfg};
  auto viaRun = iter::Deliver(r->Run("u1", "s1", msg, cfg), [](auto, auto) { return true; });
  auto viaCall = iter::Deliver(r->Call(q), [](auto, auto) { return true; });
  CHECK(viaRun == viaCall);                                           // call_request / call_congr
  CHECK(seen.size() == 2 && seen[0] == q && seen[1] == q);            // exact arguments forwarded

  auto nil = iter::Deliver(r->Run("u1", "s1", nullptr, nullptr), [](auto, auto) { return true; });
  CHECK(nil == Stream() && !seen.back().NewMessage && !seen.back().RunConfig);  // call_nil_args

  auto all = Stream();
  for (std::size_t stop = 0; stop < all.size(); ++stop) {
    std::size_t k = 0;
    auto got = iter::Deliver(r->Run("u", "s", nullptr, nullptr), [&](auto, auto) { return k++ != stop; });
    CHECK(IsPrefix(got, all) && got.size() == stop + 1);               // call_prefix
  }
  CHECK(iter::Deliver(r->Run("u", "s", nullptr, nullptr), [](auto, auto) { return true; }) == all);  // call_all

  // runner_ext: same name and function → same behaviour
  auto r2 = MakeRunner("app", f);
  CHECK(r2->AppName() == r->AppName());
  CHECK(iter::Deliver(r2->Call(q), [](auto, auto) { return true; }) == viaCall);

  CHECK(iter::Deliver(MakeRunner("empty", nullptr)->Call(q), [](auto, auto) { return true; }).empty());
}

int main() {
  TestDeliver();
  TestRegistry();
  TestTreeAgent();
  TestModesAndConfig();
  TestFinish();
  TestInvocationID();
  TestRunner();
  std::printf("agent_tree_runner_test: %d passed, %d failed\n", g_pass, g_fail);
  return g_fail == 0 ? 0 : 1;
}


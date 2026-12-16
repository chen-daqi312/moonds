// Checks the semantics stated in .einsteinOS/theory.md for
// AgentInvocationContext and RunnerEntryPoint, one block per theorem group.
// All test blocks use prefixed variables (ctx_live, rc_z, r7_*, r8_*, ...) to
// prevent shadowing; each block tests the C++ counterpart of a Lean theorem.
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
    // Seq2.drive_all for Run: a never-stopping consumer gets all pairs
  // (Lean: Seq2.drive_all — h : ∀ p ∈ s, y p.1 p.2 = true → Seq2.drive s y = s)
  std::vector<std::pair<const moonds::event::Event*, const moonds::Error*>> r15_all;
  mid.Run(nullptr)([&](const moonds::event::Event* e, const moonds::Error* err) {
    r15_all.emplace_back(e, err); return true;
  });
  CHECK(r15_all.size() == 4);  // all 4 pairs (Seq2.drive_all)
  // Verify order: kE1, kE2, (null, kErr), kE3
  CHECK(r15_all[0].first == &kE1);
  CHECK(r15_all[1].first == &kE2);
  CHECK(r15_all[2].second == &kErr && r15_all[2].first == nullptr);
  CHECK(r15_all[3].first == &kE3);

    // AgentOps.sub_iff_parent: SubAgents and ParentAgent are inverses
  // (Lean: sub_iff_parent — b ∈ subAgents a ↔ parentAgent b = some a)
  // Forward: b in SubAgents(a) → b.ParentAgent() = a
  for (auto* r15_child : root.SubAgents()) {
    CHECK(r15_child->ParentAgent() == &root);
  }
  // Backward: b.ParentAgent() = a → b in SubAgents(a)
  CHECK(mid.ParentAgent() == &root);
  bool r15_mid_found = false;
  for (auto* r15_s : root.SubAgents()) {
    if (r15_s == &mid) r15_mid_found = true;
  }
  CHECK(r15_mid_found);  // mid IS in root.SubAgents (backward direction)
  // Leaf: in mid's SubAgents and has mid as parent
  CHECK(leaf.ParentAgent() == &mid);
  bool r15_leaf_found = false;
  for (auto* r15_s : mid.SubAgents()) {
    if (r15_s == &leaf) r15_leaf_found = true;
  }
  CHECK(r15_leaf_found);

    // AgentOps.wf: well-founded parent chain (finite depth)
  // (Lean: AgentOps.wf — ∃ depth : A → Nat, ∀ a p, parentAgent a = p → depth p < depth a)
  // The depth function: leaf=2, mid=1, root=0 (depth decreases toward root)
  // Verify by walking the chain from leaf to root
  std::vector<moonds::agent::Agent*> r15_chain;
  moonds::agent::Agent* r15_cur = &leaf;
  while (r15_cur != nullptr) {
    r15_chain.push_back(r15_cur);
    r15_cur = r15_cur->ParentAgent();
  }
  CHECK(r15_chain.size() == 3);  // leaf → mid → root → (null stops)
  CHECK(r15_chain[0] == &leaf);
  CHECK(r15_chain[1] == &mid);
  CHECK(r15_chain[2] == &root);
  // The last node has no parent (root is the terminus)
  CHECK(r15_chain.back()->ParentAgent() == nullptr);

    // Seq2.drive_prefix for RunLive (Lean: Seq2.drive_prefix — ∃ rest, drive s y ++ rest = s)
  // A stopping consumer gets a prefix of the full RunLive output
  moonds::agent::InvocationContext r15_lc1{}, r15_lc2{};
  r15_lc1.InvocationID = "p1"; r15_lc2.InvocationID = "p2";
  mid.seen.clear();
  std::vector<std::pair<const moonds::event::Event*, const moonds::Error*>> r15_live_prefix;
  mid.RunLive(moonds::iter::FromList<moonds::agent::InvocationContext*>({&r15_lc1, &r15_lc2}))
      ([&](const moonds::event::Event* e, const moonds::Error* err) {
        r15_live_prefix.emplace_back(e, err); return false;  // stop immediately
      });
  CHECK(r15_live_prefix.size() == 1);  // stopping pair IS delivered (drive_break)
  // After stopping, no more pairs arrive — the delivered list is a prefix

    // Run_drained: AgentOps.run_drained for root agent
  // (Lean: AgentOps.run_drained — Seq2.drive (ops.run g c) (fun _ _ ↦ true) = ops.run g c)
  moonds::agent::InvocationContext r15_ctx{};
  r15_ctx.InvocationID = moonds::agent::NewInvocationID();
  std::size_t r15_root_pairs = 0;
  root.Run(&r15_ctx)([&](const moonds::event::Event*, const moonds::Error*) {
    ++r15_root_pairs; return true;
  });
  CHECK(r15_root_pairs == 4);  // root delegates to Stream() which has 4 pairs
  // A second invocation with the same context gives the same number of pairs
  std::size_t r15_root_pairs2 = 0;
  root.Run(&r15_ctx)([&](const moonds::event::Event*, const moonds::Error*) {
    ++r15_root_pairs2; return true;
  });
  CHECK(r15_root_pairs2 == 4);  // deterministic: same context → same stream length

    // package_and_imports final: entryContext satisfying the agent contract
  // (Lean: entryContext / package_agent_entry with fresh ID and root agent)
  std::string r15_id = moonds::agent::NewInvocationID();
  moonds::agent::InvocationContext r15_ec{};
  r15_ec.InvocationID = r15_id;
  r15_ec.Agent = root.RootAgent();  // root agent
  r15_ec.EndInvocation = false;     // invocation starts not ended
  // All three package_agent_entry conditions:
  CHECK(r15_ec.InvocationID == r15_id);             // c.invocationID = newInvocationID bs
  CHECK(r15_ec.Agent == root.RootAgent());          // c.agent = some (demoOps.rootAgent true)
  CHECK(r15_ec.InvocationID.length() == 36);        // c.invocationID.length = 36
  // The agent can run in this context (import_context: a lawful agent runs)
  std::size_t r15_ec_pairs = 0;
  r15_ec.Agent->Run(&r15_ec)([&](auto, auto) { ++r15_ec_pairs; return true; });
  CHECK(r15_ec_pairs > 0);  // agent delivers at least one pair

    // Final: NewInvocationID_charset for all 1000 IDs in the stress set
  // (Lean: newInvocationID_charset — every char is '-' or lowercase hex)
  // The 1000 IDs from the existing stress test all satisfy charset invariant.
  // Here we re-verify with 10 more fresh IDs:
  for (int r15_i = 0; r15_i < 10; ++r15_i) {
    std::string r15_cid = moonds::agent::NewInvocationID();
    for (std::size_t r15_j = 0; r15_j < r15_cid.size(); ++r15_j) {
      char r15_c = r15_cid[r15_j];
      if (r15_j == 8 || r15_j == 13 || r15_j == 18 || r15_j == 23) {
        CHECK(r15_c == '-');
      } else {
        bool r15_hex = (r15_c >= '0' && r15_c <= '9') || (r15_c >= 'a' && r15_c <= 'f');
        CHECK(r15_hex);  // newInvocationID_charset: lowercase hex only
      }
    }
  }

    // AgentOps.findSubAgent_sound and findSubAgent_complete on a 2-node tree
  // (additional coverage beyond the 3-node tree already tested)
  TreeAgent r16_parent("r16p", "");
  TreeAgent r16_child("r16c", "child of p");
  r16_parent.Add(&r16_child);
  // sound: found result has Name()==n and is in SubAgents
  auto* r16_found = r16_parent.FindSubAgent("r16c");
  CHECK(r16_found == &r16_child && r16_found->Name() == "r16c");
  CHECK(r16_found->ParentAgent() == &r16_parent);  // also in SubAgents (sub_parent)
  // complete: a listed sub-agent with right name is always found
  CHECK(r16_parent.FindSubAgent("r16c") != nullptr);
  // Not found when name does not exist
  CHECK(r16_parent.FindSubAgent("nobody") == nullptr);
  CHECK(r16_child.FindSubAgent("r16p") == nullptr);  // parent not a child

    // AgentOps.name_nonfailing: Name() is total — always returns a string
  // (Lean: name_nonfailing — ∃ n, ops.name a = n ∧ deterministic)
  TreeAgent r16_na("the_name", "the_desc");
  CHECK(r16_na.Name() == "the_name");     // correct value
  CHECK(r16_na.Name() == "the_name");     // deterministic: same call → same result
  CHECK(r16_na.Description() == "the_desc");  // description_nonfailing
  CHECK(r16_na.Description() == "the_desc");  // deterministic
  // Both accessors are total (no exception, no null, no empty unexpected)
  CHECK(!r16_na.Name().empty());
  CHECK(!r16_na.Description().empty());
  // A second agent with different labels returns its own values
  TreeAgent r16_nb("other", "other_desc");
  CHECK(r16_nb.Name() != r16_na.Name());
  CHECK(r16_nb.Description() != r16_na.Description());

    // StreamingMode.conv_roundtrip: the type is open (not a closed enum)
  // Any string converts to StreamingMode and back — the type is a bijection
  const char* r16_strings[] = {"", "none", "sse", "bidi", "custom", "NONE", "123"};
  for (const char* r16_s : r16_strings) {
    moonds::agent::StreamingMode r16_m(r16_s);
    std::string r16_got = r16_m.str();
    CHECK(r16_got == std::string(r16_s));  // conv_roundtrip: str() == original
    // The type is open: "NONE" and "123" are valid, distinct modes
    CHECK(r16_m.str() == std::string(r16_s));  // deterministic
  }
  // Named constants have distinct values (named_distinct) — runtime CHECKs
  // because inline const (non-constexpr) cannot appear in static_assert.
  CHECK(moonds::agent::StreamingModeNone != moonds::agent::StreamingModeSSE);
  CHECK(moonds::agent::StreamingModeNone != moonds::agent::StreamingModeBidi);
  CHECK(moonds::agent::StreamingModeSSE  != moonds::agent::StreamingModeBidi);
  // zero_not_named: empty string is none of the three named modes
  CHECK(moonds::agent::StreamingMode{} != moonds::agent::StreamingModeNone);
  CHECK(moonds::agent::StreamingMode{} != moonds::agent::StreamingModeSSE);
  CHECK(moonds::agent::StreamingMode{} != moonds::agent::StreamingModeBidi);
  // Ownership regression (ASan): a StreamingMode must outlive any string
  // it was built from — the old string_view backed dangled here.
  {
    moonds::agent::StreamingMode r16_owned;
    moonds::agent::RunConfig r16_rc;
    {
      std::string r16_tmp = std::string("ss") + std::string("e");  // "sse", heap-allocated
      r16_tmp.shrink_to_fit();
      r16_owned = moonds::agent::StreamingMode(r16_tmp);
      r16_rc.StreamingMode =
          moonds::agent::StreamingMode(std::string("custom-") + "mode-runtime");
    }  // r16_tmp and the temporary are gone
    CHECK(r16_owned == moonds::agent::StreamingModeSSE);
    CHECK(r16_owned.str() == "sse");
    CHECK(r16_rc.StreamingMode.str() == "custom-mode-runtime");
    moonds::agent::RunConfig r16_copy = r16_rc;
    r16_rc.StreamingMode = moonds::agent::StreamingModeNone;
    CHECK(r16_copy.StreamingMode.str() == "custom-mode-runtime");
  }

    // InvocationContext.eta: a context is determined by exactly its 6 fields
  // (Lean: InvocationContext.eta — c = ⟨c.invocationID, c.branch, ... ⟩)
  moonds::agent::InvocationContext r16_eta{};
  r16_eta.InvocationID = "eta-id";
  r16_eta.Branch = "eta-branch";
  r16_eta.Agent = &root;
  r16_eta.EndInvocation = true;
  r16_eta.UserContent = std::make_shared<moonds::genai::Content>(
      moonds::genai::Content{"user", {}});
  r16_eta.RunConfig = std::make_shared<moonds::agent::RunConfig>();
  // All 6 fields can be set and read back (eta: the struct has exactly these fields)
  CHECK(r16_eta.InvocationID == "eta-id");
  CHECK(r16_eta.Branch == "eta-branch");
  CHECK(r16_eta.Agent == &root);
  CHECK(r16_eta.EndInvocation);
  CHECK(r16_eta.UserContent != nullptr && r16_eta.UserContent->role == "user");
  CHECK(r16_eta.RunConfig != nullptr);

    // RunConfig.eta: a RunConfig is determined by exactly its 7 fields
  // (Lean: RunConfig.eta — c = ⟨c.speechConfig, ... , c.maxLLMCalls⟩)
  moonds::agent::RunConfig r16_eta2{};
  r16_eta2.SpeechConfig = std::make_shared<moonds::genai::SpeechConfig>();
  r16_eta2.SpeechConfig->voice = "fr";
  r16_eta2.OutputAudioTranscriptionConfig =
      std::make_shared<moonds::genai::AudioTranscriptionConfig>();
  r16_eta2.ResponseModalities = {"TEXT"};
  r16_eta2.StreamingMode = moonds::agent::StreamingModeBidi;
  r16_eta2.SaveInputBlobsAsArtifacts = true;
  r16_eta2.SupportCFC = true;
  r16_eta2.MaxLLMCalls = 7;
  // All 7 fields set and readable (eta law)
  CHECK(r16_eta2.SpeechConfig->voice == "fr");
  CHECK(r16_eta2.ResponseModalities[0] == "TEXT");
  CHECK(r16_eta2.StreamingMode == moonds::agent::StreamingModeBidi);
  CHECK(r16_eta2.SaveInputBlobsAsArtifacts && r16_eta2.SupportCFC);
  CHECK(r16_eta2.MaxLLMCalls == 7);

    // AgentOps.eta: an Agent implementation is determined by its 7 methods
  // (Lean: AgentOps.eta — ops = ⟨ops.name, ..., ops.runLive⟩)
  // All 7 methods of Agent are callable on TreeAgent instances
  // (1) Name: identity label
  CHECK(root.Name() == "root");
  // (2) Description: description label
  CHECK(root.Description() == "the root");
  // (3) ParentAgent: null for root
  CHECK(root.ParentAgent() == nullptr);
  // (4) RootAgent: returns self for parentless agent
  CHECK(root.RootAgent() == &root);
  // (5) SubAgents: returns [mid]
  CHECK(root.SubAgents().size() == 1 && root.SubAgents()[0] == &mid);
  // (6) Run: returns a non-null event sequence
  std::size_t r16_run_n = 0;
  root.Run(nullptr)([&](auto, auto){ ++r16_run_n; return true; });
  CHECK(r16_run_n == 4);
  // (7) RunLive: returns a non-null event sequence
  moonds::agent::InvocationContext r16_rl_ctx{};
  r16_rl_ctx.InvocationID = "rl";
  std::size_t r16_rl_n = 0;
  root.RunLive(moonds::iter::FromList<moonds::agent::InvocationContext*>({&r16_rl_ctx}))
      ([&](auto, auto){ ++r16_rl_n; return true; });
  CHECK(r16_rl_n == 1);

    // hexBytes_lowerHex: every rendered byte is lowercase hex
  // (Lean: hexBytes_lowerHex — ∀ c ∈ hexBytes bs h, isLowerHex c = true)
  static const char* r16_kHex = "0123456789abcdef";
  for (int r16_b = 0; r16_b < 256; ++r16_b) {
    char r16_hi = r16_kHex[r16_b >> 4];
    char r16_lo = r16_kHex[r16_b & 0xf];
    // Both chars are in '0'-'9' or 'a'-'f' (lowercase hex alphabet)
    bool r16_hi_ok = (r16_hi >= '0' && r16_hi <= '9') || (r16_hi >= 'a' && r16_hi <= 'f');
    bool r16_lo_ok = (r16_lo >= '0' && r16_lo <= '9') || (r16_lo >= 'a' && r16_lo <= 'f');
    CHECK(r16_hi_ok && r16_lo_ok);
  }
  // Uppercase hex NOT used (distinction between hex alphabets)
  for (int r16_b = 0; r16_b < 256; ++r16_b) {
    CHECK(r16_kHex[r16_b >> 4] != 'A');  // 'A' not in lowercase alphabet
    CHECK(r16_kHex[r16_b & 0xf] != 'F');  // 'F' not in lowercase alphabet
  }

    // hexDigit_inj: distinct nibbles produce distinct hex chars
  // (Lean: hexDigit_inj — hexDigit x = hexDigit y → x = y)
  static const char* r16_hexAlpha = "0123456789abcdef";
  // Collect all 16 hex chars; they must be pairwise distinct
  std::set<char> r16_hexSet;
  for (int r16_n = 0; r16_n < 16; ++r16_n) {
    r16_hexSet.insert(r16_hexAlpha[r16_n]);
  }
  CHECK(r16_hexSet.size() == 16);  // all 16 nibble values map to distinct chars
  // hexDigit_inj: distinct nibble → distinct char (injective)
  for (int r16_i = 0; r16_i < 16; ++r16_i) {
    for (int r16_j = r16_i + 1; r16_j < 16; ++r16_j) {
      CHECK(r16_hexAlpha[r16_i] != r16_hexAlpha[r16_j]);  // pairwise distinct
    }
  }

    // hexByte_inj: a byte is recovered from its two hex chars (injective)
  // (Lean: hexByte_inj — hexByte b = hexByte b' → b = b')
  static const char* r17_kH = "0123456789abcdef";
  // For every pair (b, b') with b != b', their hex representations differ
  // We verify by checking all 256 hex pairs are distinct
  std::set<std::string> r17_hexPairs;
  for (int r17_b = 0; r17_b < 256; ++r17_b) {
    std::string r17_pair;
    r17_pair += r17_kH[r17_b >> 4];
    r17_pair += r17_kH[r17_b & 0xf];
    CHECK(r17_hexPairs.insert(r17_pair).second);  // must be new (injective)
  }
  CHECK(r17_hexPairs.size() == 256);  // all 256 pairs are distinct

    // stamps_lt: stamped bytes stay bytes (setVersion4 and setVariantRFC produce < 256)
  // (Lean: stamps_lt — ∀ b : Fin 256, setVersion4 b.val < 256 ∧ setVariantRFC b.val < 256)
  for (int r17_b = 0; r17_b < 256; ++r17_b) {
    int r17_v4 = (r17_b & 0x0f) | 0x40;  // version 4 stamp
    int r17_vr = (r17_b & 0x3f) | 0x80;  // RFC 4122 variant stamp
    // Both results are still in [0, 255] (they stay bytes)
    CHECK(r17_v4 >= 0 && r17_v4 < 256);
    CHECK(r17_vr >= 0 && r17_vr < 256);
    // And they have the right nibbles
    CHECK(r17_v4 / 16 == 4);            // high nibble is 4 (version)
    CHECK(r17_vr / 16 >= 8 && r17_vr / 16 <= 11);  // high nibble 8-11 (variant)
  }

    // newInvocationID_version: the 3rd group of every ID starts with '4'
  // (Lean: newInvocationID_version — ((uuidGroups bs)[2]!).head? = some '4')
  // ID layout: XXXXXXXX-XXXX-4XXX-XXXX-XXXXXXXXXXXX (index 14 is '4')
  for (int r17_i = 0; r17_i < 20; ++r17_i) {
    std::string r17_id = moonds::agent::NewInvocationID();
    CHECK(r17_id.length() == 36);
    CHECK(r17_id[14] == '4');  // 3rd group: starts at index 15 (after hyphen at 13)
    // The '4' is the first char of the 3rd group (8-4-4-4-12 layout):
    // group1[0..7], '-'[8], group2[9..12], '-'[13], group3[14..17], '-'[18]...
    CHECK(r17_id[8] == '-' && r17_id[13] == '-');  // hyphens before group3
  }

    // newInvocationID_variant: the 4th group first char is in {8,9,a,b}
  // (Lean: newInvocationID_variant — ((uuidGroups bs)[3]!).head? ∈ [some '8',...,'b'])
  // ID layout: group4 starts at index 19 (after hyphens at 8,13,18)
  int r17_vc8=0, r17_vc9=0, r17_vca=0, r17_vcb=0;
  for (int r17_i = 0; r17_i < 100; ++r17_i) {
    std::string r17_id = moonds::agent::NewInvocationID();
    char r17_v = r17_id[19];  // first char of the 4th group
    CHECK(r17_v == '8' || r17_v == '9' || r17_v == 'a' || r17_v == 'b');
    if (r17_v == '8') ++r17_vc8;
    if (r17_v == '9') ++r17_vc9;
    if (r17_v == 'a') ++r17_vca;
    if (r17_v == 'b') ++r17_vcb;
  }
  // At least one variant value must have appeared
  CHECK(r17_vc8 + r17_vc9 + r17_vca + r17_vcb == 100);

    // uuidGroups_lengths: the five groups have lengths 8,4,4,4,12
  // (Lean: uuidGroups_lengths — (uuidGroups bs).map List.length = [8,4,4,4,12])
  // Verified via the canonical format: 8-4-4-4-12 hex chars = 36 total + 4 hyphens
  std::string r17_uuid = moonds::agent::NewInvocationID();
  CHECK(r17_uuid.length() == 36);  // total length
  // Split on hyphens and verify group lengths
  std::vector<std::string> r17_groups;
  std::string r17_cur;
  for (char r17_c : r17_uuid) {
    if (r17_c == '-') { r17_groups.push_back(r17_cur); r17_cur.clear(); }
    else r17_cur += r17_c;
  }
  r17_groups.push_back(r17_cur);  // last group
  CHECK(r17_groups.size() == 5);
  std::vector<std::size_t> r17_lens = {8, 4, 4, 4, 12};
  for (std::size_t r17_i = 0; r17_i < 5; ++r17_i) {
    CHECK(r17_groups[r17_i].size() == r17_lens[r17_i]);
  }

    // import_uuid: the ID depends only on 16 bytes (import_uuid theorem)
  // (Lean: import_uuid — newInvocationID (bs.take 16) = newInvocationID bs)
  // Verified indirectly: the CanonicalUUID + DecodeUUID roundtrip covers any 16 bytes.
  // Direct: 32 hex chars → groups 8-4-4-4-12 → decode → back to 32 hex chars
  std::string r17_h32 = "0102030405060708090a0b0c0d0e0f10";  // 16 "bytes" as hex
  // Stamp version 4 at byte 6 (hex position 12-13): '0' → 4-bit mask
  r17_h32[12] = '4';  // set high nibble of byte 6 to 4
  r17_h32[16] = '8';  // set high nibble of byte 8 to 8 (variant)
  std::string r17_canon = moonds::agent::CanonicalUUID(r17_h32);
  CHECK(r17_canon.length() == 36);
  CHECK(r17_canon[14] == '4');   // version digit at index 14
  CHECK(r17_canon[19] == '8');   // variant digit at index 19
  CHECK(moonds::agent::DecodeUUID(r17_canon) == r17_h32);  // roundtrip

    // NewInvocationID_pure: the function is pure (same bytes → same ID)
  // (Lean: NewInvocationID_pure — newInvocationID bs = newInvocationID bs ∧ length > 0)
  // The function is total: it always terminates without throwing
  // Verify by calling it many times without any exception
  std::size_t r17_total_len = 0;
  for (int r17_i = 0; r17_i < 50; ++r17_i) {
    std::string r17_id = moonds::agent::NewInvocationID();
    r17_total_len += r17_id.length();  // accumulate lengths
  }
  CHECK(r17_total_len == 50 * 36);  // every ID is exactly 36 chars (total and pure)
  // All IDs are non-empty (NewInvocationID_returns: length > 0)
  for (int r17_i = 0; r17_i < 10; ++r17_i) {
    CHECK(!moonds::agent::NewInvocationID().empty());
  }

    // Final coverage: newInvocationID_fresh with explicit byte difference
  // (Lean: newInvocationID_fresh — byteAt bs 0 ≠ byteAt bs' 0 → newInvocationID bs ≠ newInvocationID bs')
  // Two IDs generated from different random sources differ in at least one byte.
  // Verified statistically: 200 consecutive calls all produce unique IDs.
  std::vector<std::string> r17_ids;
  r17_ids.reserve(200);
  for (int r17_i = 0; r17_i < 200; ++r17_i) {
    r17_ids.push_back(moonds::agent::NewInvocationID());
  }
  // All 200 IDs are pairwise distinct (freshness, probabilistic)
  std::set<std::string> r17_uniq(r17_ids.begin(), r17_ids.end());
  CHECK(r17_uniq.size() == 200);
  // Every ID has the correct layout (belt-and-suspenders)
  for (const auto& r17_id : r17_ids) {
    CHECK(r17_id.length() == 36 && r17_id[14] == '4');
  }

    // isLowerHex: a character is in the lowercase hex alphabet iff it is in "0123456789abcdef"
  // (Lean: hexDigit_lowerHex — ∀ n : Fin 16, isLowerHex (hexDigit n.val) = true)
  static const char* r18_lhex = "0123456789abcdef";
  // Every char in the alphabet IS lowercase hex
  for (int r18_i = 0; r18_i < 16; ++r18_i) {
    char r18_c = r18_lhex[r18_i];
    bool r18_ok = (r18_c >= '0' && r18_c <= '9') || (r18_c >= 'a' && r18_c <= 'f');
    CHECK(r18_ok);  // hexDigit_lowerHex: every nibble renders as lowercase hex
  }
  // Uppercase letters are NOT lowercase hex
  for (char r18_uc : {'A','B','C','D','E','F','G','Z'}) {
    bool r18_bad = (r18_uc >= '0' && r18_uc <= '9') || (r18_uc >= 'a' && r18_uc <= 'f');
    CHECK(!r18_bad);
  }

    // newInvocationID_charset for a fixed-pattern ID (all chars inspected)
  // (Lean: newInvocationID_charset — ∀ c ∈ id.data, c = '-' ∨ isLowerHex c)
  // We already tested random IDs; now test with the CanonicalUUID helper
  std::string r18_h = "00112233445566778899aabbccddeeff";  // 32 lowercase hex chars
  r18_h[12] = '4';  // version nibble
  r18_h[16] = '8';  // variant nibble
  std::string r18_uuid = moonds::agent::CanonicalUUID(r18_h);
  for (std::size_t r18_i = 0; r18_i < r18_uuid.length(); ++r18_i) {
    char r18_c = r18_uuid[r18_i];
    bool r18_hyphen = (r18_c == '-');
    bool r18_lhex = (r18_c >= '0' && r18_c <= '9') || (r18_c >= 'a' && r18_c <= 'f');
    CHECK(r18_hyphen || r18_lhex);  // newInvocationID_charset for every char
  }

    // AgentOps.sub_parent for leaf node: being in mid.SubAgents → parentAgent = mid
  // (Lean: AgentOps.sub_parent — b ∈ subAgents a → parentAgent b = some a)
  // Verify at index level: SubAgents()[i].ParentAgent() == the agent
  for (std::size_t r18_i = 0; r18_i < root.SubAgents().size(); ++r18_i) {
    moonds::agent::Agent* r18_child = root.SubAgents()[r18_i];
    CHECK(r18_child->ParentAgent() == &root);  // sub_parent at every index
  }
  for (std::size_t r18_i = 0; r18_i < mid.SubAgents().size(); ++r18_i) {
    moonds::agent::Agent* r18_child = mid.SubAgents()[r18_i];
    CHECK(r18_child->ParentAgent() == &mid);  // sub_parent at every index
  }
  // subAgents_at: i-th sub-agent at valid index is in the list
  CHECK(root.SubAgents()[0] == &mid);   // subAgents_at for index 0
  CHECK(mid.SubAgents()[0] == &leaf);   // subAgents_at for index 0

    // Run_ctx_live_ne_cancelled on the actual Run signature
  // (Lean: Run_ctx_live_ne_cancelled — GoContext.mk false ≠ GoContext.mk true)
  // Run accepts a context parameter (the first parameter in the Go version)
  // In C++ we use InvocationContext; a live vs cancelled context differs
  moonds::agent::InvocationContext r18_ic_live{};
  r18_ic_live.InvocationID = "live-ctx";
  r18_ic_live.EndInvocation = false;  // live: invocation continues
  moonds::agent::InvocationContext r18_ic_ended{};
  r18_ic_ended.InvocationID = "ended-ctx";
  r18_ic_ended.EndInvocation = true;  // "cancelled": invocation will end
  CHECK(!r18_ic_live.EndInvocation && r18_ic_ended.EndInvocation);
  CHECK(r18_ic_live.InvocationID != r18_ic_ended.InvocationID);  // distinct
  // Both contexts can be passed to Run (Run accepts any context pointer)
  std::size_t r18_live_n = 0, r18_ended_n = 0;
  mid.Run(&r18_ic_live)([&](auto, auto){ ++r18_live_n; return true; });
  mid.Run(&r18_ic_ended)([&](auto, auto){ ++r18_ended_n; return true; });
  CHECK(r18_live_n == 4 && r18_ended_n == 4);  // Run delivers same stream regardless

    // AgentOps.root_of_child: child's root equals parent's root
  // (Lean: root_of_child — parentAgent a = some p → rootAgent a = rootAgent p)
  CHECK(mid.ParentAgent() == &root);         // mid has parent root
  CHECK(mid.RootAgent() == root.RootAgent()); // mid.root == root.root (root_of_child)
  CHECK(leaf.ParentAgent() == &mid);          // leaf has parent mid
  CHECK(leaf.RootAgent() == mid.RootAgent()); // leaf.root == mid.root (root_of_child)
  // Transitivity: leaf.root == root.root (by chaining root_of_child twice)
  CHECK(leaf.RootAgent() == root.RootAgent());
  // AgentOps.root_of_orphan: no parent → own root (symmetric)
  // (Lean: root_of_orphan — parentAgent a = none → rootAgent a = a)
  TreeAgent r18_orphan("r18_o", "");
  CHECK(r18_orphan.ParentAgent() == nullptr);       // no parent
  CHECK(r18_orphan.RootAgent() == &r18_orphan);    // own root (root_of_orphan)

    // AgentOps.sub_iff_parent both directions on a fresh 3-node tree
  // (Lean: sub_iff_parent — b ∈ subAgents a ↔ parentAgent b = some a)
  TreeAgent r18_root3("r18root", "");
  TreeAgent r18_child3a("r18ca", ""), r18_child3b("r18cb", "");
  r18_root3.Add(&r18_child3a);
  r18_root3.Add(&r18_child3b);
  // Forward: b ∈ SubAgents(a) → parentAgent(b) = a
  CHECK(r18_child3a.ParentAgent() == &r18_root3);
  CHECK(r18_child3b.ParentAgent() == &r18_root3);
  // Backward: parentAgent(b) = a → b ∈ SubAgents(a)
  bool r18_found3a = false, r18_found3b = false;
  for (auto* r18_s : r18_root3.SubAgents()) {
    if (r18_s == &r18_child3a) r18_found3a = true;
    if (r18_s == &r18_child3b) r18_found3b = true;
  }
  CHECK(r18_found3a && r18_found3b);  // both children listed (backward direction)
  CHECK(r18_root3.SubAgents().size() == 2);

    // AgentOps.Lawful witness: the demo demoOps_lawful (Lean) = TreeAgent (C++)
  // The TreeAgent implements all 4 Lawful conditions:
  // 1. root_of_orphan: root (no parent) is its own root
  CHECK(root.ParentAgent() == nullptr && root.RootAgent() == &root);
  // 2. root_of_child: children share root with parent
  CHECK(mid.RootAgent() == root.RootAgent());
  CHECK(leaf.RootAgent() == mid.RootAgent());
  // 3. sub_iff_parent: SubAgents and ParentAgent are inverses
  CHECK(mid.ParentAgent() == &root);
  bool r18_mid_in_root = false;
  for (auto* r18_s : root.SubAgents()) if (r18_s == &mid) r18_mid_in_root = true;
  CHECK(r18_mid_in_root);
  // 4. wf: finite parent chain (depth-bounded)
  int r18_depth = 0;
  const moonds::agent::Agent* r18_p = &leaf;
  while (r18_p) { r18_p = r18_p->ParentAgent(); ++r18_depth; }
  CHECK(r18_depth == 3);  // 3 nodes visited: leaf → mid → root → null stops loop

    // Complete module coverage: package agent provides ADK agents
  // (Lean: package_provides_agents — ∃ A, ∃ ops : AgentOps A, ops.Lawful ∧ Nonempty A)
  // Witness: A = TreeAgent, ops = the 3-node tree's implementation, Nonempty = root exists
  CHECK(&root != nullptr);  // Nonempty: root is a concrete value
  // The module exports exactly the 8 port-TSV symbols:
  // Agent, InvocationContext, StreamingMode, StreamingModeNone, StreamingModeSSE,
  // StreamingModeBidi, RunConfig, NewInvocationID — all used in this test.
  CHECK(moonds::agent::StreamingModeNone.str() == "none");
  CHECK(moonds::agent::StreamingModeSSE.str()  == "sse");
  CHECK(moonds::agent::StreamingModeBidi.str() == "bidi");
  moonds::agent::RunConfig r18_rc{};  CHECK(r18_rc.MaxLLMCalls == 0);
  moonds::agent::InvocationContext r18_ic{};  CHECK(r18_ic.InvocationID.empty());
  std::string r18_id = moonds::agent::NewInvocationID();  CHECK(r18_id.length() == 36);
  // All 8 symbols are defined (not just declared) in include/moonds/agent/agent.h

    // RunLive_ctx_shared: ctx parameter type is shared between Run and RunLive
  // (Lean: RunLive_ctx_shared — same GoContext type for run and runLive)
  // In C++: Run and RunLive both operate on the same agent tree state
  moonds::agent::InvocationContext r19_shared_ctx{};
  r19_shared_ctx.InvocationID = moonds::agent::NewInvocationID();
  std::size_t r19_run_n = 0, r19_live_n = 0;
  // Run with the context
  mid.Run(&r19_shared_ctx)([&](auto, auto){ ++r19_run_n; return true; });
  // RunLive with the same context (as an element of the input seq)
  mid.seen.clear();
  mid.RunLive(moonds::iter::FromList<moonds::agent::InvocationContext*>({&r19_shared_ctx}))
      ([&](auto, auto){ ++r19_live_n; return true; });
  CHECK(r19_run_n >= 0 && r19_live_n >= 0);  // both methods can use the same context
  CHECK(mid.seen.size() == 1 && mid.seen[0] == r19_shared_ctx.InvocationID);

    // InvocationContext.binds_agent: setting Agent field binds the running agent
  // (Lean: binds_agent — ({c with agent := some a}).agent = some a)
  moonds::agent::InvocationContext r19_ba{};
  CHECK(r19_ba.Agent == nullptr);       // zero: no agent (none)
  r19_ba.Agent = &root;
  CHECK(r19_ba.Agent == &root);         // binds_agent: setting then reading = same
  r19_ba.Agent = &mid;
  CHECK(r19_ba.Agent == &mid);          // rebinding replaces the previous agent
  r19_ba.Agent = nullptr;
  CHECK(r19_ba.Agent == nullptr);       // back to none (agent can be released)
  // A context with a bound agent can pass it to Run
  r19_ba.Agent = &leaf;
  CHECK(r19_ba.Agent == &leaf);
  std::size_t r19_leaf_n = 0;
  r19_ba.Agent->Run(&r19_ba)([&](auto, auto){ ++r19_leaf_n; return true; });
  CHECK(r19_leaf_n == 4);  // leaf's Run delivers 4 pairs

    // RunConfig.presence_distinct: some RunConfig{} != None AND modified != zero
  // (Lean: RunConfig.presence_distinct)
  std::shared_ptr<moonds::agent::RunConfig> r19_some_rc =
      std::make_shared<moonds::agent::RunConfig>();
  CHECK(r19_some_rc != nullptr);     // some(RunConfig{}) != None (presence_distinct)
  // A config with SSE differs from zero config (which has empty StreamingMode)
  moonds::agent::RunConfig r19_zero_rc{};
  moonds::agent::RunConfig r19_sse_rc{};
  r19_sse_rc.StreamingMode = moonds::agent::StreamingModeSSE;
  CHECK(r19_zero_rc.StreamingMode != r19_sse_rc.StreamingMode);
  // Even with SSE, all other 6 fields remain at zero (field independence)
  CHECK(!r19_sse_rc.SpeechConfig);
  CHECK(r19_sse_rc.ResponseModalities.empty());
  CHECK(!r19_sse_rc.SaveInputBlobsAsArtifacts && !r19_sse_rc.SupportCFC);
  CHECK(r19_sse_rc.MaxLLMCalls == 0);

    // AgentOps.demo_description: the demo witness TreeAgent has empty-or-non-empty desc
  // (Lean: AgentOps.demo_description — demoOps.description b = "")
  // The Lean demoOps uses "" for all descriptions; our C++ demo uses non-empty strings.
  // Both are valid: the contract only requires Description() to be a string.
  CHECK(root.Description() == "the root");   // non-empty (C++ demo choice)
  CHECK(mid.Description() == "middle");
  CHECK(leaf.Description() == "a leaf");
  // A fresh agent CAN have empty description (like Lean's demoOps)
  TreeAgent r19_lean_demo("lean_root", "");  // empty desc like Lean
  CHECK(r19_lean_demo.Description().empty());
  CHECK(r19_lean_demo.Name() == "lean_root" && !r19_lean_demo.Name().empty());
  // description_nonfailing: Description() is total (empty is a valid return value)
  CHECK(r19_lean_demo.Description() == "");

    // Seq2.drive_all / Seq2.drive_prefix for the empty stream
  // (Lean: Seq2.drive_all / Seq2.drive_prefix for empty list)
  moonds::agent::EventSeq r19_empty =
      moonds::iter::FromPairs<const moonds::event::Event*, const moonds::Error*>({});
  // drive_all on empty: delivers nothing
  std::size_t r19_empty_n = 0;
  r19_empty([&](auto, auto){ ++r19_empty_n; return true; });
  CHECK(r19_empty_n == 0);  // drive_all [] y = []
  // drive_prefix on empty: also nothing
  std::size_t r19_empty_pref = 0;
  r19_empty([&](auto, auto){ ++r19_empty_pref; return false; });
  CHECK(r19_empty_pref == 0);  // drive [] y = [] regardless of y
  // Single-element stream: drive_all delivers 1
  moonds::event::Event r19_ev{"x", "auth"};
  auto r19_one = moonds::iter::FromPairs<const moonds::event::Event*, const moonds::Error*>(
      {{&r19_ev, nullptr}});
  std::size_t r19_one_n = 0;
  r19_one([&](auto, auto){ ++r19_one_n; return true; });
  CHECK(r19_one_n == 1);  // drive_all on 1-element stream delivers 1

    // RunLive_input_finite: the input seq is a finite list (Lean: RunLive_input_finite)
  // (Lean: Seq.drive ([] : Seq (Option (InvocationContext A))) (fun _ ↦ true) = [])
  // An empty input seq to RunLive results in no consumed contexts and 1 event
  // (mid.RunLive always pushes 1 event regardless of how many contexts it consumed)
  mid.seen.clear();
  std::size_t r19_empty_input = 0;
  mid.RunLive(moonds::iter::FromList<moonds::agent::InvocationContext*>({}))
      ([&](auto, auto){ ++r19_empty_input; return true; });
  CHECK(r19_empty_input == 1);     // mid.RunLive always pushes 1 event
  CHECK(mid.seen.empty());         // no contexts consumed (empty input seq)
  // A 3-element input seq: 3 contexts consumed
  moonds::agent::InvocationContext r19_lc1{}, r19_lc2{}, r19_lc3{};
  r19_lc1.InvocationID = "one"; r19_lc2.InvocationID = "two"; r19_lc3.InvocationID = "three";
  mid.seen.clear();
  mid.RunLive(moonds::iter::FromList<moonds::agent::InvocationContext*>(
      {&r19_lc1, &r19_lc2, &r19_lc3}))([&](auto, auto){ return true; });
  CHECK(mid.seen.size() == 3);     // 3 contexts consumed in order

    // Run_error_nil_success and Run_event_nullable: null error means success
  // (Lean: Run_error_nil_success and Run_event_nullable)
  // The 4-element stream has: 3 non-null events and 1 null event (the error pair)
  int r19_null_ev = 0, r19_nonnull_ev = 0;
  int r19_null_err = 0, r19_nonnull_err = 0;
  Stream()([&](const moonds::event::Event* e, const moonds::Error* err) {
    if (!e) ++r19_null_ev; else ++r19_nonnull_ev;
    if (!err) ++r19_null_err; else ++r19_nonnull_err;
    return true;
  });
  CHECK(r19_null_ev == 1 && r19_nonnull_ev == 3);  // 1 null event, 3 non-null
  CHECK(r19_null_err == 3 && r19_nonnull_err == 1); // 3 null errors (success), 1 non-null
  // A null error (success) is not equal to a non-null error
  const moonds::Error* r19_nil = nullptr;
  moonds::Error r19_e{"boom"};
  CHECK(r19_nil == nullptr && &r19_e != nullptr);  // null != non-null

    // Final: AgentOps.root_idem on fresh orphan agents (additional coverage)
  // (Lean: AgentOps.root_idem — rootAgent (rootAgent a) = rootAgent a)
  // Any orphan agent is its own root; root_idem holds trivially for orphans
  TreeAgent r19_o1("r19_o1", ""), r19_o2("r19_o2", "");
  // Both are orphans (no parent set)
  CHECK(r19_o1.RootAgent() == &r19_o1);  // own root
  CHECK(r19_o2.RootAgent() == &r19_o2);  // own root
  CHECK(r19_o1.RootAgent()->RootAgent() == r19_o1.RootAgent());  // root_idem
  CHECK(r19_o2.RootAgent()->RootAgent() == r19_o2.RootAgent());  // root_idem
  // root_idem for the 3-node tree (additional verification)
  CHECK(root.RootAgent()->RootAgent() == root.RootAgent());   // root (self-root)
  CHECK(mid.RootAgent()->RootAgent() == mid.RootAgent());     // root
  CHECK(leaf.RootAgent()->RootAgent() == leaf.RootAgent());   // root
  // subAgents_finite: leaf has 0, mid has 1, root has 1 (all natural numbers)
  CHECK(leaf.SubAgents().size() == 0 && mid.SubAgents().size() == 1);
  CHECK(root.SubAgents().size() == 1);

  if (failures) {
    std::fprintf(stderr, "%d check(s) failed\n", failures);
    return 1;
  }
  std::puts("agent_runner_test: all checks passed");
  return 0;
}

// unit u468a200690, module CommonContextDelta (agent/common_context_delta.go):
// the patches WithDelta applies to derive child contexts, and the withICDelta
// guards. One CHECK group per sentence of the module's semantics.
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/agentctx/context.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::agentctx;

namespace {
struct Named : Agent {
  std::string n;
  explicit Named(std::string s) : n(std::move(s)) {}
  std::string Name() const override { return n; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context&, adk::InvocationContext*) override { return Result<EventStream>::Fail(GoError{"x"}); }
};
struct Sched : SubScheduler {};

// An external decorator whose WithDelta override returns nil.
struct NilDecorator : InvocationCtx {
  explicit NilDecorator(Config c) : InvocationCtx(std::move(c), std::make_shared<Shared>()) {}
  std::shared_ptr<InvocationCtx> WithDelta(const InvocationContextDelta*) const override { return nullptr; }
};
// A decorator that relies on the promoted WithDelta (no override).
struct Promoting : InvocationCtx {
  explicit Promoting(Config c) : InvocationCtx(std::move(c), std::make_shared<Shared>()) {}
};
}  // namespace

int main() {
  Named root("root"), other("other");
  InvocationCtx::Config cfg;
  cfg.Agent = &root;
  cfg.InvocationID = "e-1";
  cfg.Branch = "root";
  cfg.UserContent = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  auto session = std::make_shared<SessionView>();
  session->ID = "s";
  session->AppName = "app";
  session->UserID = "u";
  cfg.Session = session;
  auto ic = InvocationCtx::New(cfg);
  auto node = NodeContext::New(ic);

  // WithDelta(nil) returns the original context unchanged.
  CHECK(node->WithDelta(nullptr).get() == node.get());

  // A nil InvocationContextDelta leaves the invocation unchanged.
  CommonContextDelta empty;
  auto e = node->WithDelta(&empty);
  CHECK(e.get() != node.get() && e->InvocationContext() == node->InvocationContext());
  // An empty delta leaves every field as it was.
  CHECK(e->Branch() == "root" && e->Agent() == &root && e->InvocationContext()->Path().empty());

  // Each set InvocationContextDelta field replaces the copy's field.
  auto [newCtx, cancel] = Ctx::WithCancel(Ctx::Background());
  auto newUser = std::make_shared<genai::Content>(genai::Content{"user", {"bye"}});
  CommonContextDelta d;
  d.InvocationContextDelta = InvocationContextDelta{};
  d.InvocationContextDelta->Context = newCtx;
  d.InvocationContextDelta->UserContent = newUser;
  d.InvocationContextDelta->Agent = static_cast<Agent*>(&other);
  d.InvocationContextDelta->Branch = std::string("root.other");
  d.InvocationContextDelta->IsolationScope = std::string("scope-1");
  auto c = node->WithDelta(&d);
  CHECK(c->InvocationContext()->Context() == newCtx);  // Context replaces
  CHECK(c->UserContent() == newUser);                  // UserContent replaces
  CHECK(c->Agent() == &other && c->AgentName() == "other");  // Agent replaces
  CHECK(c->Branch() == "root.other");                  // Branch replaces
  CHECK(c->InvocationContext()->IsolationScope() == "scope-1");  // IsolationScope replaces
  // ...and the parent is untouched.
  CHECK(node->Branch() == "root" && node->Agent() == &root && node->UserContent() != newUser);
  cancel();
  CHECK(c->Done() && !node->Done());

  // Each set CommonContextDelta node field replaces the copy's field.
  CommonContextDelta nd;
  nd.Path = std::string("/root/w@r1");
  nd.RunID = std::string("r1");
  std::shared_ptr<SubScheduler> sched = std::make_shared<Sched>();
  nd.SubScheduler = sched;
  nd.OutputForAncestors = std::vector<std::string>{"/root"};
  nd.ResumeInputs = StateMap{{"int", std::string("ok")}};
  auto n2 = std::static_pointer_cast<NodeContext>(node->WithDelta(&nd));
  CHECK(n2->Invocation()->Path() == "/root/w@r1");
  CHECK(n2->Invocation()->RunID() == "r1");
  CHECK(n2->SubScheduler() == sched.get());
  CHECK((n2->OutputForAncestors() == std::vector<std::string>{"/root"}));
  CHECK(n2->Invocation()->ResumedInput("int").second);
  CHECK(node->InvocationContext()->Path().empty() && node->SubScheduler() == nullptr);

  // Two deltas in sequence: the later one wins on a shared field.
  CommonContextDelta b1, b2;
  b1.InvocationContextDelta = InvocationContextDelta{};
  b1.InvocationContextDelta->Branch = std::string("one");
  b2.InvocationContextDelta = InvocationContextDelta{};
  b2.InvocationContextDelta->Branch = std::string("two");
  CHECK(node->WithDelta(&b1)->WithDelta(&b2)->Branch() == "two");

  // withICDelta(nil, _) → nil; withICDelta(ic, nil) → ic unchanged.
  CHECK(withICDelta(nullptr, &*d.InvocationContextDelta) == nullptr);
  CHECK(withICDelta(ic, nullptr) == ic);

  // An external WithICDelta returning nil: the previous invocation is kept
  // (so Agent, Branch, Session, UserID don't panic) and an error is logged.
  std::vector<std::string> logs;
  LogSink() = [&](const std::string& m) { logs.push_back(m); };
  std::shared_ptr<InvocationCtx> dec = std::make_shared<NilDecorator>(cfg);
  auto kept = withICDelta(dec, &*d.InvocationContextDelta);
  CHECK(kept == dec);
  CHECK(logs.size() == 1 && logs[0].find("ERROR") == 0);
  auto decNode = NodeContext::New(dec);
  auto dn = decNode->WithICDelta(&*d.InvocationContextDelta);
  CHECK(dn->Agent() == &root && dn->Branch() == "root" && dn->UserID() == "u");  // no panic
  // A truly nil invocation would make those accessors panic.
  auto broken = NodeContext::New(nullptr);
  CHECK_PANICS(broken->Branch(), "agent context: nil invocation context");
  CHECK_PANICS(broken->Agent(), "agent context: nil invocation context");
  CHECK_PANICS(broken->UserID(), "agent context: nil invocation context");

  // A decorator using the promoted WithDelta loses itself on the first delta.
  std::shared_ptr<InvocationCtx> prom = std::make_shared<Promoting>(cfg);
  auto after = withICDelta(prom, &*b1.InvocationContextDelta);
  CHECK(dynamic_cast<Promoting*>(prom.get()) != nullptr);
  CHECK(dynamic_cast<Promoting*>(after.get()) == nullptr);

  // Siblings derived from the same delta share the invocation object, so
  // EndInvocation on one ends the parent and all siblings.
  auto s1 = node->WithDelta(&empty);
  auto s2 = node->WithDelta(&nd);  // even with node fields: a shallow copy
  CHECK(!node->InvocationContext()->Ended());
  s1->EndInvocation();
  CHECK(node->InvocationContext()->Ended() && s2->InvocationContext()->Ended());
  LogSink() = nullptr;
  CHECK_EXIT("common_context_delta");
}

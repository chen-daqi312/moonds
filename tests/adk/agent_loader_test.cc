// Unit uf506b4edf5, module AgentLoader (agent/loader.go).
#include <algorithm>

#include "check.h"
#include "moonds/adk/agent_loader.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
struct Named : Agent {
  std::string n;
  explicit Named(std::string s) : n(std::move(s)) {}
  std::string Name() const override { return n; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStream{}); }
};
std::shared_ptr<Agent> A(const char* n) { return std::make_shared<Named>(n); }
}  // namespace

int main() {
  auto root = A("root");
  // singleLoader
  auto sl = NewSingleLoader(root);
  CHECK(sl->ListAgents() == std::vector<std::string>{"root"});
  CHECK(sl->LoadAgent("").ok() && sl->LoadAgent("").value() == root);
  CHECK(sl->LoadAgent("root").value() == root);
  auto bad = sl->LoadAgent("other");
  CHECK(!bad.ok() && bad.error()->msg == "cannot load agent 'other' - provide an empty string or use 'root'");
  CHECK(sl->RootAgent() == root);

  // NewMultiLoader: duplicates fail (also against the root)
  auto d1 = NewMultiLoader(root, {A("a"), A("a")});
  CHECK(!d1.ok() && d1.error()->msg == "duplicate agent name: a");
  auto d2 = NewMultiLoader(root, {A("root")});
  CHECK(!d2.ok() && d2.error()->msg == "duplicate agent name: root");
  // distinct names succeed
  auto b = A("b");
  auto ml = NewMultiLoader(root, {A("a"), b});
  CHECK(ml.ok());
  auto names = ml.value()->ListAgents();
  std::sort(names.begin(), names.end());
  // ListAgents includes root and every agent, each once
  CHECK(names == (std::vector<std::string>{"a", "b", "root"}));
  CHECK(ml.value()->LoadAgent("b").value() == b);
  CHECK(ml.value()->LoadAgent("root").value() == root);
  auto nf = ml.value()->LoadAgent("zzz");
  CHECK(!nf.ok() && nf.error()->msg == "agent zzz not found.");
  // multiLoader does not treat "" as root
  CHECK(!ml.value()->LoadAgent("").ok());
  CHECK(ml.value()->RootAgent() == root);
  // both implement Loader
  Loader* l1 = sl.get();
  Loader* l2 = ml.value().get();
  CHECK(l1 && l2);
  CHECK_EXIT("agent_loader");
}

// Unit u644fec5566, module RunnerEntryExt / RunnerEntry (internal/runner/runner.go):
// the import graph behind "checking that directly in this package results in
// circular dependency", option 1's separate package, and the Run stub.
#include <memory>
#include <string>

#include "check.h"
#include "moonds/adk/runner/runner_entry_ext.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

int main() {
  using P = PkgNode;
  // The commit's edges and nothing else.
  int edges = 0;
  for (P a : kAllPkgs)
    for (P b : kAllPkgs) edges += CommitImports(a, b);
  CHECK(edges == 3);
  CHECK(ImportsStar(CommitImports, P::kRunner, P::kAdk) && ImportsStar(CommitImports, P::kRunner, P::kAgent));
  CHECK(!ImportsStar(CommitImports, P::kAdk, P::kRunner) && !ImportsStar(CommitImports, P::kAgent, P::kRunner));
  // No pair in the commit's graph is cyclic.
  for (P a : kAllPkgs)
    for (P b : kAllPkgs) CHECK(!HasCycle(CommitImports, a, b));
  // Adding the edge a direct check needs closes a cycle in both directions.
  CHECK(HasCycle(DirectCheckImports, P::kRunner, P::kAgent) && HasCycle(DirectCheckImports, P::kAgent, P::kRunner));
  // Option 1: runnerSep imports adk and agent; nothing imports runnerSep; acyclic.
  CHECK(Opt1Imports(P::kRunnerSep, P::kAdk) && Opt1Imports(P::kRunnerSep, P::kAgent));
  for (P a : kAllPkgs) {
    CHECK(!Opt1Imports(a, P::kRunnerSep));
    for (P b : kAllPkgs) CHECK(!HasCycle(Opt1Imports, a, b));
  }
  // Transitive reach through one intermediate: runnerSep -> agent -> adk.
  CHECK(ImportsStar(Opt1Imports, P::kRunnerSep, P::kAdk));

  // RunnerEntry: Run panics "unimplemened" for every input, compatible or not.
  Runner r;
  r.AppName = "app";
  Context ctx;
  auto cfc = std::make_shared<AgentRunConfig>();
  cfc->SupportCFC = true;
  CHECK_PANICS(r.Run(ctx, "u", "s", nullptr, nullptr), "unimplemened");
  CHECK_PANICS(r.Run(ctx, "u", "s", nullptr, cfc), "unimplemened");
  CHECK(!IsCompatible(*cfc, AgentKind::kOther) && IsCompatible(*cfc, AgentKind::kLlm));
  CHECK(IsCompatible(AgentRunConfig{}, AgentKind::kOther));
  CHECK_EXIT("adk_runner_import_graph_test");
}

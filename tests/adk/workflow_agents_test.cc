// Workflow agents: order, loop termination and parallel branches.
#include "moonds/adk/workflow_agents.h"

#include "check.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
class Echo : public TreeAgent {
 public:
  bool escalate;
  int runs = 0;
  Echo(std::string n, bool esc = false) : TreeAgent(std::move(n), ""), escalate(esc) {}
  Result<EventStream> Run(Context&, InvocationContext* ic) override {
    ++runs;
    auto e = NewEvent(ic->InvocationID);
    e->Author = Name();
    e->Branch = ic->Branch;
    if (escalate && runs == 2) {
      EventAction a;
      a.Escalate = true;
      e->Actions.push_back(a);
    }
    return Result<EventStream>::Ok(EventStreamOf({{e, std::nullopt}}));
  }
};
}  // namespace

int main() {
  Context ctx;
  InvocationContext ic;
  ic.Branch = "root";
  auto a = std::make_shared<Echo>("a");
  auto b = std::make_shared<Echo>("b");
  SequentialAgent seq("seq", "", {a, b});
  auto ev = Drain(seq.Run(ctx, &ic).value()).first;
  CHECK(ev.size() == 2 && ev[0]->Author == "a" && ev[1]->Author == "b");
  CHECK(ParentOf(a.get()) == &seq);
  auto l = std::make_shared<Echo>("l");
  LoopAgent loop3("loop", "", {l}, 3);
  CHECK(Drain(loop3.Run(ctx, &ic).value()).first.size() == 3);
  auto esc = std::make_shared<Echo>("e", true);
  LoopAgent loopEsc("loop2", "", {esc}, 0);
  CHECK(Drain(loopEsc.Run(ctx, &ic).value()).first.size() == 2);
  auto p1 = std::make_shared<Echo>("p1");
  auto p2 = std::make_shared<Echo>("p2");
  ParallelAgent par("par", "", {p1, p2});
  auto pe = Drain(par.Run(ctx, &ic).value()).first;
  CHECK(pe.size() == 2 && pe[0]->Branch == "root.par.p1" && pe[1]->Branch == "root.par.p2");
  CHECK_EXIT("adk_workflow_agents_test");
}

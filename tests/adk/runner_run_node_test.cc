// Unit uc77548bb9c, module RunnerRunNode (runner/run_node.go).
#include <string>
#include "moonds/adk/runner/runner_uc77.h"
#include "check.h"
using namespace moonds::adk;using namespace moonds::adk::runner;
struct NopA:Agent{std::string Name()const override{return"nop";}std::string Description()const override{return"";}Result<EventStream>Run(Context&,InvocationContext*)override{return Result<EventStream>::Ok(EventStream{});}};
int main(){
  NopA nop;
  CHECK(!IsLlmAgent(&nop)&&!IsLlmAgent(nullptr));
  auto e=BuildRunnerNode(nullptr);CHECK(!e.ok()&&e.error()->msg=="node runtime: agent cannot be nil");
  auto ok=BuildRunnerNode(&nop);CHECK(ok.ok()&&ok.value()=="nop");
  bool failed=false,compacted=false;
  auto co=[&]()->bool{if(failed||compacted)return false;compacted=true;return true;};
  CHECK(co()&&!co());
  compacted=false;failed=true;CHECK(!co());
  CHECK_EXIT("adk_runner_run_node_test");
}

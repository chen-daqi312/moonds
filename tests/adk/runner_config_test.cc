// Unit uc77548bb9c, module Runner (runner/runner.go — RunOptions).
#include <any>
#include <map>
#include <string>
#include <vector>
#include "moonds/adk/runner/runner_uc77.h"
#include "moonds/adk/inmemory_session.h"
#include "check.h"
using namespace moonds::adk;using namespace moonds::adk::runner;
struct NopB:Agent{std::string Name()const override{return"nop";}std::string Description()const override{return"";}Result<EventStream>Run(Context&,InvocationContext*)override{return Result<EventStream>::Ok(EventStream{});}};
int main(){
  NopB ag;CounterUuidSource ids;InMemorySessionService mem(ids);
  Runner r{"app",&ag,&mem};CHECK(r.AppName=="app"&&r.Agent==&ag&&r.SessionService==&mem);
  Runner zero;CHECK(zero.Agent==nullptr&&zero.SessionService==nullptr);
  RunOptions opts;CHECK(opts.stateDelta.empty()&&!opts.yieldUserMessage);
  std::map<std::string,std::any>delta{{"k",std::any(1)}};
  RunOptions o1;WithStateDelta(delta)(o1);CHECK(o1.stateDelta.size()==1&&o1.stateDelta.count("k"));
  RunOptions o2;WithYieldUserMessage()(o2);CHECK(o2.yieldUserMessage);
  auto app=ApplyRunOptions({WithStateDelta(delta),WithYieldUserMessage()});
  CHECK(!app.stateDelta.empty()&&app.yieldUserMessage);
  {Context ctx;CHECK_PANICS(r.Run(ctx,"u","s",nullptr,nullptr),"unimplemened");}
  {Context ctx;CHECK_PANICS(zero.Run(ctx,"u","s",nullptr,nullptr),"unimplemened");}
  CHECK_EXIT("adk_runner_config_test");
}

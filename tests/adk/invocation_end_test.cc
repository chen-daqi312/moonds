// unit u468a200690, module InvocationEndTest (agent_test.go,
// TestNewInvocationContext_End): an agent blocks until its context is
// cancelled; ic.End(errors.New("end")) runs concurrently; the stream's first
// item carries the cancellation error and context.Cause(ctx) is exactly the
// error given to End.
#include <atomic>
#include <chrono>
#include <functional>
#include <memory>
#include <thread>

#include "check.h"
#include "moonds/adk/agent.h"
#include "moonds/adk/cancel_cause.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
using RunFn = std::function<Result<EventStream>(Context&, InvocationContext*)>;

// type testAgent struct { run func(...) }: Name "TestAgent", Description "",
// Run delegates to run.
struct testAgent : Agent {
  RunFn run;
  std::string Name() const override { return "TestAgent"; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context& ctx, InvocationContext* ic) override { return run(ctx, ic); }
};

// waitForCancel: blocks on ctx.Done(), then yields (nil, ctx.Err()).
RunFn waitForCancel(std::shared_ptr<CancelCauseContext> ctx, std::atomic<bool>& waiting) {
  return [ctx, &waiting](Context&, InvocationContext*) {
    EventStream s = [ctx, &waiting](const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
      waiting = true;
      while (!ctx->Done()) std::this_thread::sleep_for(std::chrono::milliseconds(1));
      yield(nullptr, CtxErr(*ctx));
    };
    return Result<EventStream>::Ok(s);
  };
}
}  // namespace

int main() {
  testAgent agent;
  // testAgent.Name() = "TestAgent"; Description() = "".
  CHECK(agent.Name() == "TestAgent" && agent.Description() == "");

  auto [ctx, ic] = NewInvocationContext(Context{}, &agent);
  // Before End the context is live: Err and Cause are nil.
  CHECK(!ctx->Done() && !CtxErr(*ctx) && !ctx->Cause());

  std::atomic<bool> waiting{false};
  agent.run = waitForCancel(ctx, waiting);
  // testAgent.Run delegates to its run callback.
  Context gctx{};
  auto res = agent.Run(gctx, &ic);
  CHECK(res.ok());

  // The test calls ic.End(errors.New("end")) concurrently.
  std::thread ender([&ic = ic, &waiting] {
    while (!waiting) std::this_thread::sleep_for(std::chrono::milliseconds(1));
    ic.End(GoError{"end"});
  });

  // for ev, err := range stream { ...; break on non-nil err }.
  int items = 0;
  std::shared_ptr<Event> firstEvent = std::make_shared<Event>();
  Err firstErr;
  res.value()([&](std::shared_ptr<Event> ev, Err err) {
    ++items;
    firstEvent = ev;
    firstErr = err;
    return !err;  // the loop breaks on the first non-nil err
  });
  ender.join();

  // One item: a nil event with the cancellation error.
  CHECK(items == 1);
  CHECK(firstEvent == nullptr);
  CHECK(firstErr.has_value());
  CHECK(firstErr == CtxErr(*ctx));
  // context.Cause(ctx) is exactly the error passed to End.
  CHECK(ctx->Cause() == Err(GoError{"end"}));
  // Once cancelled, Err and Cause agree that the context is cancelled.
  CHECK(ctx->Done() && CtxErr(*ctx).has_value() == ctx->Cause().has_value());
  // First cause wins: a later End changes nothing.
  ic.End(GoError{"again"});
  CHECK(ctx->Cause() == Err(GoError{"end"}));
  CHECK_EXIT("invocation_end");
}

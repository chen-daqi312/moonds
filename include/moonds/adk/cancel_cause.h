// agent.go / agent_test.go: ctx.Err() of the context NewInvocationContext
// binds. context.WithCancelCause reports the cause through context.Cause and
// context.Canceled through ctx.Err(), whatever the cause.
#pragma once

#include "moonds/adk/agent.h"

namespace moonds {
namespace adk {

// ctx.Err(): nil while live, context.Canceled once cancelled.
inline Err CtxErr(const CancelCauseContext& ctx) {
  if (!ctx.Done()) return std::nullopt;
  return GoError{"context canceled"};
}

}  // namespace adk
}  // namespace moonds

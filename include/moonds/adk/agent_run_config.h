// agent.go: how a run uses its AgentRunConfig. The zero configuration has no
// LLM call limit, no CFC and no streaming.
#pragma once

#include "moonds/adk/agent.h"

namespace moonds {
namespace adk {

// The streaming mode a run actually uses: the zero configuration (empty
// StreamingMode) streams nothing, i.e. behaves as StreamingModeNone. A set
// mode is used as given.
inline StreamingMode EffectiveStreamingMode(const AgentRunConfig& c) {
  return c.StreamingMode == StreamingMode() ? StreamingModeNone : c.StreamingMode;
}
// MaxLLMCalls <= 0 means no limit on LLM calls.
inline bool LLMCallLimitSet(const AgentRunConfig& c) noexcept { return c.MaxLLMCalls > 0; }

}  // namespace adk
}  // namespace moonds

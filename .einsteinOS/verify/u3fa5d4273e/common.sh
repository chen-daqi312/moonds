# Shared settings for unit u3fa5d4273e: one test per theory module.
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2;exit 2;;esac
CXX_BIN="${CXX:-g++}"
if ! command -v "$CXX_BIN" >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ];then CXX_BIN=/usr/local/corex/bin/clang++;fi
export CXX="$CXX_BIN"
CMAKE_BIN="$(command -v cmake3 2>/dev/null||command -v cmake)"
# AgentInvocationContext, InvocationEndTest, EventModel, GeminiContentStream,
# LlmAgentRuntime, LlmRequestResponse, RunnerEntry(+Ext), ToolContext, EinsteinOSIntegration
UNIT_TESTS="agent_invocation_context invocation_context invocation_end event_model event_model_behavior gemini_content_stream llm_agent llm_request_response runner_entry runner_entry_ext tool_context ref_integration"
cmake_cfg(){ # dir buildtype extra-cxxflags
  local dir="$1" bt="$2" fl="${3:-}"
  if [ -f "$dir/CMakeCache.txt" ];then
    local home; home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$dir/CMakeCache.txt")"
    [ "$home" = "$ROOT" ] || rm -rf "$dir"
  fi
  "$CMAKE_BIN" -S "$ROOT" -B "$dir" -DCMAKE_BUILD_TYPE="$bt" -DBUILD_TESTING=ON -DCMAKE_CXX_FLAGS="$fl"
  "$CMAKE_BIN" --build "$dir" -j"$(nproc)"
}
unit_compile(){ # dir extra-flags
  local dir="$1" fl="${2:-}" t
  for t in $UNIT_TESTS;do
    "$CXX_BIN" -std=c++17 -I"$ROOT/include" -I"$ROOT/tests/adk" -Wall -Wextra -Werror $fl \
      "$ROOT/tests/adk/${t}_test.cc" "$dir/libmoonds_adk.a" -pthread -o "$dir/u3fa_${t}_test"
  done
}

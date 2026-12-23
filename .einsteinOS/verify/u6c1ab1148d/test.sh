#!/usr/bin/env bash
# Smoke test for unit u6c1ab1148d. Runs every ctest entry (Release and
# ASan+UBSan) and, by name, the tests of this unit's modules:
#   adk_llm_agent_test            — LLMAgent (agent/llm_agent.go)
#   adk_agent_transfer_test       — AgentTransferTool (agent/agent_transfer.go)
#   adk_a2a_client_provider_test  — A2AClientProvider (agent/remoteagent/v2/client.go)
#   adk_workflow_agents_test      — workflow agents described by the agent card
#   adk_agent_card_skills_test    — AgentCardSkills (server/adka2a/v2/agent_card.go)
#   adk_remote_agent_test         — RemoteAgent card source / origins (a2a_agent.go)
#   adk_remote_agent_utils_test   — RemoteAgentUtils (agent/remoteagent/v2/utils.go)
#   adk_a2a_run_processor_test    — A2ARunProcessor (a2a_agent_run_processor.go)
#   adk_remote_agent_run_test     — RemoteAgent.Run (a2a_agent.go)
#   adk_adka_executor_test        — AdkaExecutor (adka2a/executor.go)
#   adk_server_a2a_executor_test  — ServerA2AExecutor (server/adka2a/executor.go)
# Fails if building or testing changed any file of the source tree.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
TESTS="adk_llm_agent_test adk_agent_transfer_test adk_a2a_client_provider_test adk_workflow_agents_test
adk_agent_card_skills_test adk_remote_agent_test adk_remote_agent_utils_test adk_a2a_run_processor_test
adk_remote_agent_run_test adk_adka_executor_test adk_server_a2a_executor_test"

tree_sum() {
  (cd "$ROOT" && find . -path ./.git -prune -o -type f -print0 | LC_ALL=C sort -z \
    | xargs -0 -r sha1sum | sha1sum | cut -d' ' -f1)
}
BEFORE="$(tree_sum)"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
for t in $TESTS; do (cd "$BUILD" && "$BUILD/$t"); done

if [ -f "$ASAN/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$ASAN"; fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then
  export CXX=/usr/local/corex/bin/clang++
fi
cmake -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON \
  -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
cmake --build "$ASAN" -j"$(nproc)"
(cd "$ASAN" && ctest --output-on-failure)
for t in $TESTS; do (cd "$ASAN" && "$ASAN/$t"); done

AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ]; then
  echo "smoke changed the source tree $ROOT:" >&2
  (cd "$ROOT" && git status --short --ignored) >&2
  exit 3
fi
echo "source tree unchanged by build and test ($AFTER)"

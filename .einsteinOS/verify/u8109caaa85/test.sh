#!/usr/bin/env bash
# Run the unit's tests; builds first if needed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"
[ -x "$BUILD/agent_runner_test" ] || bash "$(dirname "$0")/build.sh"
ctest --test-dir "$BUILD" --output-on-failure

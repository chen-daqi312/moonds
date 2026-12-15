#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"
bash "$(dirname "$0")/build.sh"
cd "$BUILD"
ctest --output-on-failure

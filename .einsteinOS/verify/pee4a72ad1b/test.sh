#!/usr/bin/env bash
# Unit pee4a72ad1b: run value test for all 24 port-mapped definitions, then full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/pee4a72ad1b
./test_pee4a72ad1b_port
ctest --output-on-failure

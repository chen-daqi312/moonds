#!/usr/bin/env bash
# Unit pee4a72ad1b: run the port value test, then the full ctest suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/pee4a72ad1b
./test_pee4a72ad1b_port
ctest --output-on-failure

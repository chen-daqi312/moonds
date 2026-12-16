#!/bin/bash
set -e
cd "$(dirname "$0")/../../.."
g++ -std=c++14 -Wall -Wextra -I include -c src/cpp/CDRMessageCreator.cpp -o CDRMessageCreator.o
echo "build: CDRMessageCreator.o compiled successfully"


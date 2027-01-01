#!/usr/bin/env bash
# Sentence: The link is announced before it runs and after it finishes.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs; R="$(recipe eRTPS)"
check five_lines '[ "$(echo "$R" | wc -l)" = 5 ]'
check building_first '[[ "$(echo "$R" | sed -n 1p)" == *"Building target: eRTPS"* ]]'
check invoking_second '[[ "$(echo "$R" | sed -n 2p)" == *"Invoking: Cross G++ Linker"* ]]'
check finished_fourth '[[ "$(echo "$R" | sed -n 4p)" == *"Finished building target: eRTPS"* ]]'
finish

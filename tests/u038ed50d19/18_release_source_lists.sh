#!/usr/bin/env bash
# Sentence: The source lists run from sources.mk to objects.mk, nine files in all.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs; ORD=$(order)
check sources_bracketed '[[ "$ORD" == "../makefile.init sources.mk utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk utils/pcTests/MessageCreatorTest/subdir.mk src/cpp/subdir.mk output/eprosimartps/release/subdir.mk output/eprosimartps/debug/subdir.mk subdir.mk objects.mk p.d a.d z.d ../makefile.defs ../makefile.targets " ]]'
check source_count '[ "$(echo $FRAGS | wc -w)" = 10 ] && [ "$(echo "$FRAGS" | grep -c "\.mk$")" = 9 ]'
finish

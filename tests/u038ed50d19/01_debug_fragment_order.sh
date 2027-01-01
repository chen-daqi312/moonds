#!/usr/bin/env bash
# Sentence: the fragments are included in a fixed order: ../makefile.init first, objects.mk last of the
# fragment block, then the dependency files, then ../makefile.defs; ../makefile.targets is last.
CONFIG=Debug; . "$(dirname "$0")/lib.inc"
EXPECT="../makefile.init sources.mk utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/subdir.mk utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/subdir.mk utils/pcTests/MsgCreateReceive/subdir.mk utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk utils/pcTests/MessageCreatorTest/subdir.mk src/cpp/subdir.mk output/eprosimartps/release/subdir.mk output/eprosimartps/debug/subdir.mk subdir.mk objects.mk"
check fragment_list '[ "$(echo $FRAGS)" = "$EXPECT" ]'
check thirteen_fragments '[ "$(echo "$FRAGS" | wc -l)" = 13 ]'
fresh; stubs; ORD=$(order)
check init_first '[[ "$ORD" == "../makefile.init sources.mk "* ]]'
check block_in_order '[[ "$ORD" == "$EXPECT p.d a.d z.d ../makefile.defs ../makefile.targets " ]]'
check objects_last_of_block '[[ "$ORD" == *"objects.mk p.d "* ]]'
check defs_after_deps '[[ "$ORD" == *"z.d ../makefile.defs ../makefile.targets " ]]'
check targets_last '[ "$(tail -n1 makefile)" = "-include ../makefile.targets" ]'
finish

#!/usr/bin/env bash
# [S5] The output-directory path is sed-escaped by turning every '/' into '\/', so no unescaped '/'
# remains, and the escaped path works as a sed replacement.
. "$(dirname "$0")/mk.inc"
e="$(var PARTICIPANTTEST_SED_OUTPUT_DIR_DEBUG)"
check sedEscape_example '[ "$e" = ".\/output\/ParticipantTest\/debug" ]'
deep="$(var PARTICIPANTTEST_SED_OUTPUT_DIR OUTDIR=/a//b/c)"
# every '/' preceded by a backslash, and no leading '/'
unescaped() { printf '%s' "$1" | awk '{ n=0; for (i=1;i<=length($0);i++) if (substr($0,i,1)=="/" && (i==1 || substr($0,i-1,1)!="\\")) n++; print n }'; }
check sedEscape_escaped '[ "$(unescaped "$deep")" = 0 ] && [ "$(unescaped "$e")" = 0 ]'
check escaped_count     '[ "$(printf %s "$deep" | tr -cd / | wc -c)" = 6 ]'
rewritten="$(echo 'f.o: f.cpp' | sed "s/^\(.*\)\.o:/$e\/\1.o:/")"
check sed_replacement   '[ "$rewritten" = "./output/ParticipantTest/debug/f.o: f.cpp" ]'
finish

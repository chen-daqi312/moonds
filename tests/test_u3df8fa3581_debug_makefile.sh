#!/usr/bin/env bash
# Unit u3df8fa3581: DebugBuildMakefile. Each base theorem is evaluated once by running
# Debug/makefile with GNU make in a scratch tree (stub includes announce themselves); then every
# sentence_summary_*, sentence_semantics_* and sentence_statement_* is checked as the conjunction
# of the theorems the theory names for it.
set -u
MK="$(cd "$(dirname "$0")/.." && pwd)/Debug/makefile"
[ -f "$MK" ] || { echo "FAIL: $MK missing"; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
declare -A R   # theorem -> 0 (holds) / 1 (fails)
thm() { if eval "$2"; then R[$1]=0; echo "ok   thm $1"; else R[$1]=1; echo "FAIL thm $1"; fi; }

SRCS=(sources.mk
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk
  utils/pcTests/MessageCreatorTest/subdir.mk src/cpp/subdir.mk
  output/eprosimartps/release/subdir.mk output/eprosimartps/debug/subdir.mk
  subdir.mk objects.mk)
DEPVARS=(C++_DEPS C_DEPS CC_DEPS CPP_DEPS CXX_DEPS C_UPPER_DEPS)   # depVarsList
ALLINC=(../makefile.init "${SRCS[@]}" ../makefile.defs ../makefile.targets)

tree() {  # tree MASK [EXISTS]: scratch tree; dep var i non-empty iff bit i of MASK;
          # include file j exists iff bit j of EXISTS (default: all)
  local mask=$1 ex=${2:-4095} j=0 f
  rm -rf "$T/w"; mkdir -p "$T/w/Debug"; cp "$MK" "$T/w/Debug/makefile"; cd "$T/w/Debug" || exit 1
  for f in "${ALLINC[@]}"; do
    if (( (ex >> j) & 1 )); then mkdir -p "$(dirname "$f")"; echo "\$(info INC $f)" > "$f"; fi
    j=$((j+1))
  done
  { echo "OBJS := a.o b.o"; echo "USER_OBJS := u.o"; echo "LIBS := -lpthread"
    for i in "${!DEPVARS[@]}"; do
      if (( (mask >> i) & 1 )); then echo "${DEPVARS[$i]} := d$i.d"; echo "\$(info INC d$i.d)" > "d$i.d"
      else echo "${DEPVARS[$i]} :=   "; fi
    done; } > "$T/vars.mk"
  # objects.mk (when present) defines the build variables, as the generated one does
  [ -e objects.mk ] && cat "$T/vars.mk" >> objects.mk
  touch a.o b.o u.o
}
incs() { make -n "${1:-all}" 2>/dev/null | sed -n 's/^INC //p' | tr '\n' ' '; }
rcp()  { make -n "$1" 2>/dev/null | grep -v '^INC '; }
want_deps() { local mask=$1 s="" i; for i in "${!DEPVARS[@]}"; do (( (mask >> i) & 1 )) && s+="d$i.d "; done; echo "$s"; }

# --- base theorems ---
tree 63
thm generated 'sed -n 2p makefile | grep -q "Automatically-generated file. Do not edit!"'
thm rm_def '[ "$(make -s --eval="z:;@echo \$(RM)" z 2>/dev/null | grep -v ^INC)" = "rm -rf" ]'
ORD=$(incs)
thm init_first '[ "${ORD%% *}" = "../makefile.init" ]'
thm targets_last '[ "$(echo $ORD | awk "{print \$NF}")" = "../makefile.targets" ]'
S=$(printf "%s " "${SRCS[@]}")
thm sources_bracketed '[ "${SRCS[0]}" = sources.mk ] && [ "${SRCS[8]}" = objects.mk ] && [[ "$ORD" == "../makefile.init $S"* ]]'
thm source_count '[ "$(grep -c "^-include [^$].*\.mk$" makefile)" = 12 ]'
thm defs_position '[ "$ORD" = "../makefile.init $S$(want_deps 63)../makefile.defs ../makefile.targets " ]'
ok=0; for m in 0 5 63; do tree $m; o=$(incs clean); [ "$o" = "../makefile.init $S../makefile.defs ../makefile.targets " ] || ok=1; done
thm clean_no_deps '[ $ok = 0 ]'
ok=0; for m in $(seq 0 63); do tree $m; for g in all eRTPS dependents; do
  o=$(incs $g); [ "$o" = "../makefile.init $S$(want_deps $m)../makefile.defs ../makefile.targets " ] || ok=1; done; done
thm deps_included '[ $ok = 0 ]'
ok=0; for m in 0 21 42 62; do tree $m; o=$(incs); for i in "${!DEPVARS[@]}"; do
  (( (m >> i) & 1 )) || { [[ "$o" == *"d$i.d"* ]] && ok=1; }; done; done
thm empty_var_skipped '[ $ok = 0 ]'
tree 0
thm all_deps 'make -p -n all 2>/dev/null | grep -qx "all: eRTPS"'
thm target_deps 'make -p -n all 2>/dev/null | grep -qx "eRTPS: a.o b.o u.o"'
LINK=$(rcp eRTPS)
thm link_command 'grep -qxF "g++  -o \"eRTPS\" a.o b.o u.o -lpthread" <<<"$LINK"'
thm all_is_link '[ -n "$LINK" ] && [ "$(rcp all)" = "$LINK" ]'
thm link_announced '[ "$(sed -n 1p <<<"$LINK")" = "echo '"'"'Building target: eRTPS'"'"'" ] && [ "$(sed -n 4p <<<"$LINK")" = "echo '"'"'Finished building target: eRTPS'"'"'" ]'
tree 0; sp=' '; echo "OBJS := a.o b.o$sp" >> ../makefile.defs; echo "EXECUTABLES := x.bin$sp" >> ../makefile.defs
touch x.bin eRTPS other.cpp
thm clean_removes '[ "$(rcp clean)" = "rm -rf a.o b.o x.bin  eRTPS"$'"'"'\n'"'"'"echo '"'"' '"'"'" ] && make -s clean >/dev/null 2>&1 && ! ls a.o b.o x.bin eRTPS >/dev/null 2>&1 && [ -e other.cpp ] && make -s clean RM=false >/dev/null 2>&1'
tree 0; touch all clean dependents
thm phony_targets 'make -p -n 2>/dev/null | grep -qx ".PHONY: all clean dependents" && [ -n "$(rcp all)" ] && [ -n "$(rcp clean)" ]'
tree 0; printf '%%.i: ; @echo x > $@\n%%.o: %%.i ; @cp $< $@\n' >> ../makefile.targets
thm secondary_empty 'make -p -n 2>/dev/null | grep -qx ".SECONDARY:" && make -s q.o >/dev/null 2>&1 && [ -e q.i ]'
tree 0; ok=0
for g in dependents install foo eRTPS2 makefile; do [ -z "$(make -s -n $g 2>/dev/null | grep -v ^INC)" ] || ok=1; done
thm other_goal_empty '[ $ok = 0 ]'
ok=0; for ex in 0 1 2048 1365 2730 4095; do tree 63 $ex; make -n all >/dev/null 2>&1 || ok=1; o=$(incs); j=0; w=""
  for f in "${ALLINC[@]}"; do
    (( (ex >> j) & 1 )) && w+="$f "
    j=$((j+1)); [ $j = 10 ] && (( (ex >> 9) & 1 )) && w+="$(want_deps 63)"
  done
  [ "$o" = "$w" ] || ok=1; done
thm includes_optional '[ $ok = 0 ]'

# --- sentences: each holds iff all of its named theorems hold ---
fail=0
sent() { local n=$1 t; shift; for t in "$@"; do [ "${R[$t]:-1}" = 0 ] || { echo "FAIL $n ($t)"; fail=$((fail+1)); return; }; done; echo "ok   $n"; }
sent summary_1 init_first sources_bracketed targets_last
sent summary_2 clean_no_deps deps_included
sent summary_3 link_command all_is_link
sent summary_4 clean_removes
sent semantics_1 generated;            sent semantics_2 rm_def
sent semantics_3 init_first;           sent semantics_4 sources_bracketed source_count
sent semantics_5 defs_position;        sent semantics_6 targets_last
sent semantics_7 includes_optional;    sent semantics_8 clean_no_deps
sent semantics_9 deps_included empty_var_skipped
sent semantics_10 all_deps all_is_link; sent semantics_11 target_deps
sent semantics_12 link_command;        sent semantics_13 link_announced
sent semantics_14 clean_removes;       sent semantics_15 phony_targets
sent semantics_16 secondary_empty;     sent semantics_17 other_goal_empty
sent statement_1 init_first;           sent statement_2 rm_def
sent statement_3 sources_bracketed source_count
sent statement_4 clean_no_deps;        sent statement_5 deps_included empty_var_skipped
sent statement_6 defs_position;        sent statement_7 all_deps all_is_link
sent statement_8 target_deps;          sent statement_9 link_announced
sent statement_10 link_command;        sent statement_11 link_announced
sent statement_12 clean_removes;       sent statement_13 phony_targets
sent statement_14 secondary_empty;     sent statement_15 targets_last
sent statement_16 includes_optional;   sent statement_17 other_goal_empty
for t in "${!R[@]}"; do [ "${R[$t]}" = 0 ] || fail=$((fail+1)); done
[ $fail = 0 ] && echo "Debug makefile: 20 theorems, 38 sentences passed" || echo "$fail failure(s)"
exit $fail


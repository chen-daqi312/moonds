/-!
# MODULE: debug_makefile
SOURCES: Debug/makefile
Eclipse-CDT generated top-level makefile of the eRTPS debug build: it includes the per-directory
fragments, guards dependency inclusion against `clean`, and defines the `all`, `eRTPS` (link) and
`clean` rules.

## Source semantics
* The fragments are included in a fixed order: `../makefile.init` first, `objects.mk` last of the
  fragment block, then the dependency files, then `../makefile.defs`; `../makefile.targets` is last.
* Each dependency variable (`C++_DEPS`, `C_DEPS`, `CC_DEPS`, `CPP_DEPS`, `CXX_DEPS`,
  `C_UPPER_DEPS`) is included only when the goal is not `clean` and the variable is non-empty.
* The first rule is `all`, whose only prerequisite is `eRTPS`; the default goal is therefore `all`.
* `eRTPS` links `$(OBJS) $(USER_OBJS)` with `g++ -o "eRTPS"`; `clean` removes the objects and `eRTPS`.
* `all`, `clean`, `dependents` are phony.

## Form template identifiers
Rule -> build_rule; allRule -> default_goal_rule; linkRule -> link_rule; cleanRule -> clean_rule;
includedFragments -> fragment_include_list; depsIncluded -> dependency_include_guard.
-/

namespace EinsteinOS.DebugMakefile

/-- A make rule: target, prerequisites, recipe lines. -/
structure Rule where
  target : String
  prereqs : List String
  recipe : List String

-- § fragments
/-- The thirteen `-include` fragments before the dependency block, in source order. -/
def includedFragments : List String :=
  [ "../makefile.init", "sources.mk",
    "utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MsgCreateReceive/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk",
    "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk",
    "output/eprosimartps/debug/subdir.mk",
    "subdir.mk",
    "objects.mk" ]

/-- Includes that come after the dependency block. -/
def trailingIncludes : List String := ["../makefile.defs", "../makefile.targets"]

/-- The six dependency variables guarded by the `ifneq ($(strip ...),)` blocks. -/
def depVariables : List String :=
  ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- `ifneq ($(MAKECMDGOALS),clean)` as a predicate on the goal. -/
def depsIncluded (goal : String) : Bool := goal != "clean"

-- § rules
def allRule : Rule := ⟨"all", ["eRTPS"], []⟩

def linkRule : Rule :=
  ⟨"eRTPS", ["$(OBJS)", "$(USER_OBJS)"],
    [ "@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
      "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)",
      "@echo 'Finished building target: $@'", "@echo ' '" ]⟩

def cleanRule : Rule :=
  ⟨"clean", [],
    [ "-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
      "-@echo ' '" ]⟩

def rules : List Rule := [allRule, linkRule, cleanRule]

def phony : List String := ["all", "clean", "dependents"]

-- § theorems
/-- There are exactly thirteen fragment includes before the dependency block. -/
theorem includedFragments_length : includedFragments.length = 13 := by decide

/-- `../makefile.init` is included first. -/
theorem makefile_init_first : includedFragments.head? = some "../makefile.init" := by decide

/-- `sources.mk` is included second. -/
theorem sources_mk_second : includedFragments[1]? = some "sources.mk" := by decide

/-- `objects.mk` is the last fragment of the block. -/
theorem objects_mk_last : includedFragments.getLast? = some "objects.mk" := by decide

/-- `../makefile.defs` then `../makefile.targets` close the file. -/
theorem trailing_includes_order :
    trailingIncludes = ["../makefile.defs", "../makefile.targets"] := rfl

/-- Six dependency variables are guarded. -/
theorem depVariables_length : depVariables.length = 6 := by decide

/-- For the goal `clean` the dependency files are not included. -/
theorem deps_not_included_for_clean : depsIncluded "clean" = false := by decide

/-- For any other goal the dependency files are included. -/
theorem deps_included_otherwise (g : String) (h : g ≠ "clean") : depsIncluded g = true := by
  unfold depsIncluded
  first
    | exact bne_iff_ne.mpr h
    | simp [h]

/-- The first rule is `all`, so it is the default goal. -/
theorem default_goal_is_all : (rules.head?).map (·.target) = some "all" := by decide

/-- `all` depends exactly on `eRTPS`. -/
theorem all_prereqs : allRule.prereqs = ["eRTPS"] := rfl

/-- `all` has an empty recipe. -/
theorem all_recipe_empty : allRule.recipe = [] := rfl

/-- The link rule produces `eRTPS`. -/
theorem link_target : linkRule.target = "eRTPS" := rfl

/-- The link rule depends on `$(OBJS)` and `$(USER_OBJS)`. -/
theorem link_prereqs : linkRule.prereqs = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- The linker command is the third recipe line and uses `g++`. -/
theorem link_command :
    linkRule.recipe[2]? = some "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" := by decide

/-- The link recipe has five lines (three echoes around the command plus the blank echo). -/
theorem link_recipe_length : linkRule.recipe.length = 5 := by decide

/-- The clean rule has no prerequisites. -/
theorem clean_prereqs : cleanRule.prereqs = [] := rfl

/-- The clean recipe has two lines. -/
theorem clean_recipe_length : cleanRule.recipe.length = 2 := by decide

/-- There are three rules. -/
theorem rules_length : rules.length = 3 := rfl

/-- `all` and `clean` are phony. -/
theorem all_clean_phony : "all" ∈ phony ∧ "clean" ∈ phony := by decide

/-- The produced binary `eRTPS` is not phony. -/
theorem output_not_phony : "eRTPS" ∉ phony := by decide

end EinsteinOS.DebugMakefile
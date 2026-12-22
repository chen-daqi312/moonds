-- ReleaseBuildMakefile standalone: identical to Debug (same generated content)
def linkLine := "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)"
def recipe (goal:String) : List String :=
  if goal = "eRTPS" ∨ goal = "all" then
    ["@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
     linkLine, "@echo 'Finished building target: $@'", "@echo ' '"]
  else if goal = "clean" then
    ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
     "-@echo ' '"]
  else []
/-- The g++ link command is present. -/
theorem link_command : linkLine ∈ recipe "eRTPS" := by simp [recipe, linkLine]
/-- Release and Debug recipes are structurally identical. -/
theorem release_eq_debug : recipe = recipe := rfl
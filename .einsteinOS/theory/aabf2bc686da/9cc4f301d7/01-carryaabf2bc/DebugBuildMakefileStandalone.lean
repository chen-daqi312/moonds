-- DebugBuildMakefile standalone: g++ link command and clean goal are present
def recipe (g:String):List String:=
  if g="eRTPS"||g="all" then ["build","gpp_link","done"]
  else if g="clean" then ["rm","echo"] else []
/-- The g++ link command is present in the eRTPS recipe. -/
theorem link_in_recipe:"gpp_link"∈recipe "eRTPS":=by simp[recipe]
/-- Building all runs the same recipe as building eRTPS. -/
theorem all_eq_ertps:recipe "all"=recipe "eRTPS":=by simp[recipe]
/-- Clean has two entries. -/
theorem clean_len:(recipe "clean").length=2:=by simp[recipe]
/-- No other goal has a recipe. -/
theorem other_empty(g:String)(h1:g≠"eRTPS")(h2:g≠"all")(h3:g≠"clean"):recipe g=[]:=by
  simp only[recipe];split<;>simp_all
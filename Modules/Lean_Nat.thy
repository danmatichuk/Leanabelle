theory Lean_Nat
  imports Lean_Core
begin

text \<open>
  The basic library of natural numbers, and what it needs.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_plan "../plans/Init.SimpLemmas.plan"
lean_module "../export/mod/Init.SimpLemmas.sexp"
lean_plan "../plans/Init.Data.Zero.plan"
lean_module "../export/mod/Init.Data.Zero.sexp"
lean_plan "../plans/Init.Data.NeZero.plan"
lean_module "../export/mod/Init.Data.NeZero.sexp"
lean_plan "../plans/Init.Grind.Attr.plan"
lean_module "../export/mod/Init.Grind.Attr.sexp"
lean_plan "../plans/Init.Grind.Interactive.plan"
lean_module "../export/mod/Init.Grind.Interactive.sexp"
lean_plan "../plans/Init.Grind.Tactics.plan"
lean_module "../export/mod/Init.Grind.Tactics.sexp"
lean_plan "../plans/Init.Data.Nat.Basic.plan"
lean_module "../export/mod/Init.Data.Nat.Basic.sexp"
lean_plan "../plans/Init.ByCases.plan"
lean_module "../export/mod/Init.ByCases.sexp"
lean_plan "../plans/Init.PropLemmas.plan"
lean_module "../export/mod/Init.PropLemmas.sexp"
lean_plan "../plans/Init.Data.Nat.MinMax.plan"
lean_module "../export/mod/Init.Data.Nat.MinMax.sexp"

end

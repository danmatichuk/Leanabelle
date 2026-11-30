theory Lean_Nat
  imports Lean_Core
begin

text \<open>
  The basic library of natural numbers, and what it needs.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.SimpLemmas.sexp"
lean_module "../export/mod/Init.Data.Zero.sexp"
lean_module "../export/mod/Init.Data.NeZero.sexp"
lean_module "../export/mod/Init.Grind.Attr.sexp"
lean_module "../export/mod/Init.Grind.Interactive.sexp"
lean_module "../export/mod/Init.Grind.Tactics.sexp"
lean_module "../export/mod/Init.Data.Nat.Basic.sexp"
lean_module "../export/mod/Init.ByCases.sexp"
lean_module "../export/mod/Init.PropLemmas.sexp"
lean_module "../export/mod/Init.Data.Nat.MinMax.sexp"

end

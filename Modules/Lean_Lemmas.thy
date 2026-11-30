theory Lean_Lemmas
  imports Lean_Data
begin

text \<open>
  The lemmas on \<open>Nat\<close> (\<open>Init.Data.Nat.Lemmas\<close>) with what they import beyond the modules before:
  \<open>Bool\<close>, \<open>Int\<close> with its order and division, the order classes, \<open>gcd\<close>, and \<open>omega\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Data.Nat.Log2.sexp"
lean_module "../export/mod/Init.TacticsExtra.sexp"
lean_module "../export/mod/Init.Data.RArray.sexp"
lean_module "../export/mod/Init.Data.Bool.sexp"
lean_module "../export/mod/Init.Classical.sexp"
lean_module "../export/mod/Init.LawfulBEqTactics.sexp"
lean_module "../export/mod/Init.Data.Prod.sexp"
lean_module "../export/mod/Init.Data.Nat.Internal.Linear.sexp"
lean_module "../export/mod/Init.Data.Int.DivMod.Basic.sexp"
lean_module "../export/mod/Init.Data.Int.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Order.Classes.sexp"
lean_module "../export/mod/Init.Data.Order.Factories.sexp"
lean_module "../export/mod/Init.Data.BEq.sexp"
lean_module "../export/mod/Init.Data.Order.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Int.Order.sexp"
lean_module "../export/mod/Init.Omega.Int.sexp"
lean_module "../export/mod/Init.RCases.sexp"
lean_module "../export/mod/Init.Data.Int.DivMod.Bootstrap.sexp"
lean_module "../export/mod/Init.Data.Nat.Gcd.sexp"
lean_module "../export/mod/Init.Omega.IntList.sexp"
lean_module "../export/mod/Init.Omega.Coeffs.sexp"
lean_module "../export/mod/Init.Data.ToString.Macro.sexp"
lean_module "../export/mod/Init.Omega.LinearCombo.sexp"
lean_module "../export/mod/Init.Omega.Constraint.sexp"
lean_module "../export/mod/Init.Omega.Logic.sexp"
lean_module "../export/mod/Init.Data.Nat.Order.sexp"
lean_module "../export/mod/Init.Omega.sexp"
lean_module "../export/mod/Init.Data.Nat.Mod.sexp"
lean_module "../export/mod/Init.Data.Nat.Lemmas.sexp"

end

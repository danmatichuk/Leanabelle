theory Lean_Lemmas
  imports Lean_Data
begin

text \<open>
  The lemmas on \<open>Nat\<close> (\<open>Init.Data.Nat.Lemmas\<close>) with what they import beyond the modules before:
  \<open>Bool\<close>, \<open>Int\<close> with its order and division, the order classes, \<open>gcd\<close>, and \<open>omega\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_plan "../plans/Init.Data.Nat.Log2.plan"
lean_module "../export/mod/Init.Data.Nat.Log2.sexp"
lean_plan "../plans/Init.TacticsExtra.plan"
lean_module "../export/mod/Init.TacticsExtra.sexp"
lean_plan "../plans/Init.Data.RArray.plan"
lean_module "../export/mod/Init.Data.RArray.sexp"
lean_plan "../plans/Init.Data.Bool.plan"
lean_module "../export/mod/Init.Data.Bool.sexp"
lean_plan "../plans/Init.Classical.plan"
lean_module "../export/mod/Init.Classical.sexp"
lean_plan "../plans/Init.LawfulBEqTactics.plan"
lean_module "../export/mod/Init.LawfulBEqTactics.sexp"
lean_plan "../plans/Init.Data.Prod.plan"
lean_module "../export/mod/Init.Data.Prod.sexp"
lean_plan "../plans/Init.Data.Nat.Internal.Linear.plan"
lean_module "../export/mod/Init.Data.Nat.Internal.Linear.sexp"
lean_plan "../plans/Init.Data.Int.DivMod.Basic.plan"
lean_module "../export/mod/Init.Data.Int.DivMod.Basic.sexp"
lean_plan "../plans/Init.Data.Int.Lemmas.plan"
lean_module "../export/mod/Init.Data.Int.Lemmas.sexp"
lean_plan "../plans/Init.Data.Order.Classes.plan"
lean_module "../export/mod/Init.Data.Order.Classes.sexp"
lean_plan "../plans/Init.Data.Order.Factories.plan"
lean_module "../export/mod/Init.Data.Order.Factories.sexp"
lean_plan "../plans/Init.Data.BEq.plan"
lean_module "../export/mod/Init.Data.BEq.sexp"
lean_plan "../plans/Init.Data.Order.Lemmas.plan"
lean_module "../export/mod/Init.Data.Order.Lemmas.sexp"
lean_plan "../plans/Init.Data.Int.Order.plan"
lean_module "../export/mod/Init.Data.Int.Order.sexp"
lean_plan "../plans/Init.Omega.Int.plan"
lean_module "../export/mod/Init.Omega.Int.sexp"
lean_plan "../plans/Init.RCases.plan"
lean_module "../export/mod/Init.RCases.sexp"
lean_plan "../plans/Init.Data.Int.DivMod.Bootstrap.plan"
lean_module "../export/mod/Init.Data.Int.DivMod.Bootstrap.sexp"
lean_plan "../plans/Init.Data.Nat.Gcd.plan"
lean_module "../export/mod/Init.Data.Nat.Gcd.sexp"
lean_plan "../plans/Init.Omega.IntList.plan"
lean_module "../export/mod/Init.Omega.IntList.sexp"
lean_plan "../plans/Init.Omega.Coeffs.plan"
lean_module "../export/mod/Init.Omega.Coeffs.sexp"
lean_plan "../plans/Init.Data.ToString.Macro.plan"
lean_module "../export/mod/Init.Data.ToString.Macro.sexp"
lean_plan "../plans/Init.Omega.LinearCombo.plan"
lean_module "../export/mod/Init.Omega.LinearCombo.sexp"
lean_plan "../plans/Init.Omega.Constraint.plan"
lean_module "../export/mod/Init.Omega.Constraint.sexp"
lean_plan "../plans/Init.Omega.Logic.plan"
lean_module "../export/mod/Init.Omega.Logic.sexp"
lean_plan "../plans/Init.Data.Nat.Order.plan"
lean_module "../export/mod/Init.Data.Nat.Order.sexp"
lean_plan "../plans/Init.Omega.plan"
lean_module "../export/mod/Init.Omega.sexp"
lean_plan "../plans/Init.Data.Nat.Mod.plan"
lean_module "../export/mod/Init.Data.Nat.Mod.sexp"
text \<open>
  Two theorems by \<open>omega\<close> (\<open>Nat.sub_max_sub_left\<close>, \<open>Nat.sub_min_sub_left\<close>) have proofs of
  2.3 million nodes unshared (9,000 shared), above the usual limit; here they are taken.
\<close>
declare [[lean_max_size = 50000000]]
lean_plan "../plans/Init.Data.Nat.Lemmas.plan"
lean_module "../export/mod/Init.Data.Nat.Lemmas.sexp"
declare [[lean_max_size = 5000000]]

end

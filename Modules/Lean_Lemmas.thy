theory Lean_Lemmas
  imports Lean_Data
begin

text \<open>
  The lemmas on \<open>Nat\<close> (\<open>Init.Data.Nat.Lemmas\<close>) with what they import beyond the modules before:
  \<open>Bool\<close>, \<open>Int\<close> with its order and division, the order classes, \<open>gcd\<close>, and \<open>omega\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Log2\<close> "../export/mod/Init.Data.Nat.Log2.sexp" "../plans/Init.Data.Nat.Log2.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_TacticsExtra\<close> "../export/mod/Init.TacticsExtra.sexp" "../plans/Init.TacticsExtra.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_RArray\<close> "../export/mod/Init.Data.RArray.sexp" "../plans/Init.Data.RArray.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Bool\<close> "../export/mod/Init.Data.Bool.sexp" "../plans/Init.Data.Bool.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Classical\<close> "../export/mod/Init.Classical.sexp" "../plans/Init.Classical.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_LawfulBEqTactics\<close> "../export/mod/Init.LawfulBEqTactics.sexp" "../plans/Init.LawfulBEqTactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Prod\<close> "../export/mod/Init.Data.Prod.sexp" "../plans/Init.Data.Prod.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Internal_Linear\<close> "../export/mod/Init.Data.Nat.Internal.Linear.sexp" "../plans/Init.Data.Nat.Internal.Linear.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Int_DivMod_Basic\<close> "../export/mod/Init.Data.Int.DivMod.Basic.sexp" "../plans/Init.Data.Int.DivMod.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Int_Lemmas\<close> "../export/mod/Init.Data.Int.Lemmas.sexp" "../plans/Init.Data.Int.Lemmas.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Order_Classes\<close> "../export/mod/Init.Data.Order.Classes.sexp" "../plans/Init.Data.Order.Classes.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Order_Factories\<close> "../export/mod/Init.Data.Order.Factories.sexp" "../plans/Init.Data.Order.Factories.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_BEq\<close> "../export/mod/Init.Data.BEq.sexp" "../plans/Init.Data.BEq.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Order_Lemmas\<close> "../export/mod/Init.Data.Order.Lemmas.sexp" "../plans/Init.Data.Order.Lemmas.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Int_Order\<close> "../export/mod/Init.Data.Int.Order.sexp" "../plans/Init.Data.Int.Order.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega_Int\<close> "../export/mod/Init.Omega.Int.sexp" "../plans/Init.Omega.Int.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_RCases\<close> "../export/mod/Init.RCases.sexp" "../plans/Init.RCases.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Int_DivMod_Bootstrap\<close> "../export/mod/Init.Data.Int.DivMod.Bootstrap.sexp" "../plans/Init.Data.Int.DivMod.Bootstrap.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Gcd\<close> "../export/mod/Init.Data.Nat.Gcd.sexp" "../plans/Init.Data.Nat.Gcd.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega_IntList\<close> "../export/mod/Init.Omega.IntList.sexp" "../plans/Init.Omega.IntList.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega_Coeffs\<close> "../export/mod/Init.Omega.Coeffs.sexp" "../plans/Init.Omega.Coeffs.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_ToString_Macro\<close> "../export/mod/Init.Data.ToString.Macro.sexp" "../plans/Init.Data.ToString.Macro.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega_LinearCombo\<close> "../export/mod/Init.Omega.LinearCombo.sexp" "../plans/Init.Omega.LinearCombo.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega_Constraint\<close> "../export/mod/Init.Omega.Constraint.sexp" "../plans/Init.Omega.Constraint.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega_Logic\<close> "../export/mod/Init.Omega.Logic.sexp" "../plans/Init.Omega.Logic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Order\<close> "../export/mod/Init.Data.Nat.Order.sexp" "../plans/Init.Data.Nat.Order.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Omega\<close> "../export/mod/Init.Omega.sexp" "../plans/Init.Omega.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Mod\<close> "../export/mod/Init.Data.Nat.Mod.sexp" "../plans/Init.Data.Nat.Mod.plan"\<close>
text \<open>
  Two theorems by \<open>omega\<close> (\<open>Nat.sub_max_sub_left\<close>, \<open>Nat.sub_min_sub_left\<close>) have proofs of
  2.3 million nodes unshared (9,000 shared), above the usual limit; here they are taken.
\<close>
declare [[lean_max_size = 50000000]]
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Lemmas\<close> "../export/mod/Init.Data.Nat.Lemmas.sexp" "../plans/Init.Data.Nat.Lemmas.plan"\<close>
declare [[lean_max_size = 5000000]]

end

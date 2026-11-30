theory Lean_Array
  imports Lean_List
begin

text \<open>
  The lemmas on arrays (\<open>Init.Data.Array.Lemmas\<close>), on division of integers
  (\<open>Init.Data.Int.DivMod.Lemmas\<close>) and on \<open>Fin\<close> (\<open>Init.Data.Fin.Lemmas\<close>), with what they
  import beyond the modules before.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]


lean_plan "../plans/Init.Grind.Util.plan"
lean_module "../export/mod/Init.Grind.Util.sexp"
lean_plan "../plans/Init.Data.List.TakeDrop.plan"
lean_module "../export/mod/Init.Data.List.TakeDrop.sexp"
lean_plan "../plans/Init.Data.List.Sublist.plan"
lean_module "../export/mod/Init.Data.List.Sublist.sexp"
lean_plan "../plans/Init.Data.List.Count.plan"
lean_module "../export/mod/Init.Data.List.Count.sexp"
lean_plan "../plans/Init.Data.Subtype.Basic.plan"
lean_module "../export/mod/Init.Data.Subtype.Basic.sexp"
lean_plan "../plans/Init.Data.List.Attach.plan"
lean_module "../export/mod/Init.Data.List.Attach.sexp"
lean_plan "../plans/Init.Data.Array.Bootstrap.plan"
lean_module "../export/mod/Init.Data.Array.Bootstrap.sexp"
lean_plan "../plans/Init.Data.List.Monadic.plan"
lean_module "../export/mod/Init.Data.List.Monadic.sexp"
lean_plan "../plans/Init.Data.Nat.PowMod.plan"
lean_module "../export/mod/Init.Data.Nat.PowMod.sexp"
lean_plan "../plans/Init.Hints.plan"
lean_module "../export/mod/Init.Hints.sexp"
lean_plan "../plans/Init.Data.Fin.Lemmas.plan"
lean_module "../export/mod/Init.Data.Fin.Lemmas.sexp"
lean_plan "../plans/Init.Data.List.Impl.plan"
lean_module "../export/mod/Init.Data.List.Impl.sexp"
lean_plan "../plans/Init.Data.Function.plan"
lean_module "../export/mod/Init.Data.Function.sexp"
lean_plan "../plans/Init.Data.List.Zip.plan"
lean_module "../export/mod/Init.Data.List.Zip.sexp"
lean_plan "../plans/Init.Data.List.Range.plan"
lean_module "../export/mod/Init.Data.List.Range.sexp"
lean_plan "../plans/Init.Data.List.Find.plan"
lean_module "../export/mod/Init.Data.List.Find.sexp"
lean_plan "../plans/Init.Data.List.Pairwise.plan"
lean_module "../export/mod/Init.Data.List.Pairwise.sexp"
lean_plan "../plans/Init.Data.List.Erase.plan"
lean_module "../export/mod/Init.Data.List.Erase.sexp"
lean_plan "../plans/Init.Data.List.Nat.TakeDrop.plan"
lean_module "../export/mod/Init.Data.List.Nat.TakeDrop.sexp"
lean_plan "../plans/Init.Data.List.Nat.Erase.plan"
lean_module "../export/mod/Init.Data.List.Nat.Erase.sexp"
lean_plan "../plans/Init.Data.List.Nat.Modify.plan"
lean_module "../export/mod/Init.Data.List.Nat.Modify.sexp"
lean_plan "../plans/Init.Data.List.Nat.InsertIdx.plan"
lean_module "../export/mod/Init.Data.List.Nat.InsertIdx.sexp"
lean_plan "../plans/Init.Data.List.ToArray.plan"
lean_module "../export/mod/Init.Data.List.ToArray.sexp"
lean_plan "../plans/Init.Data.List.Nat.BEq.plan"
lean_module "../export/mod/Init.Data.List.Nat.BEq.sexp"
lean_plan "../plans/Init.Data.Array.DecidableEq.plan"
lean_module "../export/mod/Init.Data.Array.DecidableEq.sexp"
lean_plan "../plans/Init.Data.Subtype.Order.plan"
lean_module "../export/mod/Init.Data.Subtype.Order.sexp"
lean_plan "../plans/Init.Data.List.MinMax.plan"
lean_module "../export/mod/Init.Data.List.MinMax.sexp"
lean_plan "../plans/Init.Data.List.Nat.Basic.plan"
lean_module "../export/mod/Init.Data.List.Nat.Basic.sexp"
lean_plan "../plans/Init.Data.Nat.Simproc.plan"
lean_module "../export/mod/Init.Data.Nat.Simproc.sexp"
lean_plan "../plans/Init.Data.Array.Lemmas.plan"
lean_module "../export/mod/Init.Data.Array.Lemmas.sexp"
lean_plan "../plans/Init.Data.Nat.Div.Lemmas.plan"
lean_module "../export/mod/Init.Data.Nat.Div.Lemmas.sexp"
lean_plan "../plans/Init.Data.Int.DivMod.Lemmas.plan"
lean_module "../export/mod/Init.Data.Int.DivMod.Lemmas.sexp"


end

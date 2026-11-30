theory Lean_Array
  imports Lean_List
begin

text \<open>
  The lemmas on arrays (\<open>Init.Data.Array.Lemmas\<close>), on division of integers
  (\<open>Init.Data.Int.DivMod.Lemmas\<close>) and on \<open>Fin\<close> (\<open>Init.Data.Fin.Lemmas\<close>), with what they
  import beyond the modules before.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]


lean_module "../export/mod/Init.Grind.Util.sexp"
lean_module "../export/mod/Init.Data.List.TakeDrop.sexp"
lean_module "../export/mod/Init.Data.List.Sublist.sexp"
lean_module "../export/mod/Init.Data.List.Count.sexp"
lean_module "../export/mod/Init.Data.Subtype.Basic.sexp"
lean_module "../export/mod/Init.Data.List.Attach.sexp"
lean_module "../export/mod/Init.Data.Array.Bootstrap.sexp"
lean_module "../export/mod/Init.Data.List.Monadic.sexp"
lean_module "../export/mod/Init.Data.Nat.PowMod.sexp"
lean_module "../export/mod/Init.Hints.sexp"
lean_module "../export/mod/Init.Data.Fin.Lemmas.sexp"
lean_module "../export/mod/Init.Data.List.Impl.sexp"
lean_module "../export/mod/Init.Data.Function.sexp"
lean_module "../export/mod/Init.Data.List.Zip.sexp"
lean_module "../export/mod/Init.Data.List.Range.sexp"
lean_module "../export/mod/Init.Data.List.Find.sexp"
lean_module "../export/mod/Init.Data.List.Pairwise.sexp"
lean_module "../export/mod/Init.Data.List.Erase.sexp"
lean_module "../export/mod/Init.Data.List.Nat.TakeDrop.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Erase.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Modify.sexp"
lean_module "../export/mod/Init.Data.List.Nat.InsertIdx.sexp"
lean_module "../export/mod/Init.Data.List.ToArray.sexp"
lean_module "../export/mod/Init.Data.List.Nat.BEq.sexp"
lean_module "../export/mod/Init.Data.Array.DecidableEq.sexp"
lean_module "../export/mod/Init.Data.Subtype.Order.sexp"
lean_module "../export/mod/Init.Data.List.MinMax.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Basic.sexp"
lean_module "../export/mod/Init.Data.Nat.Simproc.sexp"
lean_module "../export/mod/Init.Data.Array.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Nat.Div.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Int.DivMod.Lemmas.sexp"


end

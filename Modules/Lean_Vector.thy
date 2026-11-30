theory Lean_Vector
  imports Lean_UInt
begin

text \<open>
  The lemmas on sorting lists (\<open>Init.Data.List.Sort.Lemmas\<close>) and on vectors
  (\<open>Init.Data.Vector.Lemmas\<close>), with what they import beyond the modules before.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Data.List.Sort.Basic.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Range.sexp"
lean_module "../export/mod/Init.Data.List.Perm.sexp"
lean_module "../export/mod/Init.Data.List.Sort.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Array.MinMax.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Sum.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Prod.sexp"
lean_module "../export/mod/Init.Data.Array.Nat.sexp"
lean_module "../export/mod/Init.Data.Iterators.Basic.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Monadic.Partial.sexp"
lean_module "../export/mod/Init.Data.Iterators.Internal.LawfulMonadLiftFunction.sexp"
lean_module "../export/mod/Init.WFExtrinsicFix.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Monadic.Total.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Monadic.Loop.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Monadic.Collect.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Monadic.Basic.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.UpwardEnumerable.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.PRange.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Monadic.Access.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.RangeIterator.sexp"
lean_module "../export/mod/Init.Data.Array.InsertIdx.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Count.sexp"
lean_module "../export/mod/Init.Data.Array.Count.sexp"
lean_module "../export/mod/Init.Data.Array.Attach.sexp"
lean_module "../export/mod/Init.Data.Option.List.sexp"
lean_module "../export/mod/Init.Data.Option.Array.sexp"
lean_module "../export/mod/Init.Data.Option.Attach.sexp"
lean_module "../export/mod/Init.Data.Fin.Fold.sexp"
lean_module "../export/mod/Init.Data.List.OfFn.sexp"
lean_module "../export/mod/Init.Data.List.MapIdx.sexp"
lean_module "../export/mod/Init.Data.Array.Monadic.sexp"
lean_module "../export/mod/Init.Data.List.FinRange.sexp"
lean_module "../export/mod/Init.Data.Array.OfFn.sexp"
lean_module "../export/mod/Init.Data.Array.MapIdx.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.Basic.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Partial.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Total.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Collect.sexp"
lean_module "../export/mod/Init.Data.Iterators.Consumers.Loop.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.Iterators.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.Instances.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.Nat.sexp"
lean_module "../export/mod/Init.Data.Vector.Basic.sexp"
lean_module "../export/mod/Init.Data.List.Nat.Find.sexp"
lean_module "../export/mod/Init.Data.Array.Find.sexp"
lean_module "../export/mod/Init.Data.Vector.Lemmas.sexp"

end

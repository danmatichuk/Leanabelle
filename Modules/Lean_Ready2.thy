theory Lean_Ready2
  imports Lean_Ready1
begin

text \<open>
  Every module of \<open>Init\<close> whose imports were in the chain after \<open>Lean_Ready1\<close> (48 modules,
  2,381 declarations).
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Data.Nat.Power2.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Nat.Internal.sexp"
lean_module "../export/mod/Init.Data.Nat.Compare.sexp"
lean_module "../export/mod/Init.Data.Int.Gcd.sexp"
lean_module "../export/mod/Init.Data.String.PosRaw.sexp"
lean_module "../export/mod/Init.Data.ByteArray.Lemmas.sexp"
lean_module "../export/mod/Init.Grind.Ring.Basic.sexp"
lean_module "../export/mod/Init.Data.Nat.Sqrt.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Order.Ord.sexp"
lean_module "../export/mod/Init.Data.Int.DivMod.sexp"
lean_module "../export/mod/Init.Grind.Ordered.Module.sexp"
lean_module "../export/mod/Init.Grind.Homo.Fin.sexp"
lean_module "../export/mod/Init.Grind.Homo.Extra.sexp"
lean_module "../export/mod/Init.Data.Iterators.Combinators.Monadic.FilterMap.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Consumers.Collect.sexp"
lean_module "../export/mod/Init.Data.List.SplitOn.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Range.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Slice.Operations.sexp"
lean_module "../export/mod/Init.Data.List.Nat.sexp"
lean_module "../export/mod/Init.Data.List.Int.sexp"
lean_module "../export/mod/Init.Data.List.Sort.sexp"
lean_module "../export/mod/Init.Data.List.Scan.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Int.Bitwise.sexp"
lean_module "../export/mod/Init.Data.Int.Compare.sexp"
lean_module "../export/mod/Init.Data.Array.QSort.sexp"
lean_module "../export/mod/Init.Data.Array.Perm.sexp"
lean_module "../export/mod/Init.Data.Array.Range.sexp"
lean_module "../export/mod/Init.Data.Array.Int.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Consumers.Access.sexp"
lean_module "../export/mod/Init.Data.Slice.List.Basic.sexp"
lean_module "../export/mod/Init.Data.Iterators.Combinators.Take.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Combinators.Monadic.Take.sexp"
lean_module "../export/mod/Init.Data.UInt.Log2.sexp"
lean_module "../export/mod/Init.Data.Option.sexp"
lean_module "../export/mod/Init.Data.Sum.Lemmas.sexp"
lean_module "../export/mod/Init.Data.Subtype.sexp"
lean_module "../export/mod/Init.Data.Vector.MapIdx.sexp"
lean_module "../export/mod/Init.Data.Vector.Zip.sexp"
lean_module "../export/mod/Init.Data.Vector.Monadic.sexp"
lean_module "../export/mod/Init.Data.Vector.Erase.sexp"
lean_module "../export/mod/Init.Data.Vector.Extract.sexp"
lean_module "../export/mod/Init.Data.Vector.Find.sexp"
lean_module "../export/mod/Init.Data.Iterators.Combinators.Append.sexp"
lean_module "../export/mod/Init.Data.Iterators.Combinators.Monadic.ULift.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Combinators.Monadic.Append.sexp"
lean_module "../export/mod/Init.Data.Iterators.Combinators.Attach.sexp"
lean_module "../export/mod/Init.Data.Iterators.Lemmas.Combinators.Monadic.Attach.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.Map.sexp"

end

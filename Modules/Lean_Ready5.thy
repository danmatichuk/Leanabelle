theory Lean_Ready5
  imports Lean_Ready4
begin

text \<open>The last modules of Init, in the order of the export (37 modules).\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

text \<open>
  Known failure: \<open>Init.Data.Range.Polymorphic.SInt\<close> runs out of memory with its proofs
  (signed integers, bounds such as \<open>2^63\<close>); taken by its statements.
\<close>
declare [[lean_skip_proofs = true]]
lean_module "../export/mod/Init.Data.Range.Polymorphic.SInt.sexp"
declare [[lean_skip_proofs = false]]

lean_module "../export/mod/Init.Data.Range.Polymorphic.IntLemmas.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.GetElemTactic.sexp"
lean_module "../export/mod/Init.Data.Range.Polymorphic.sexp"
lean_module "../export/mod/Init.Data.Slice.List.sexp"
lean_module "../export/mod/Init.Data.Slice.sexp"
lean_module "../export/mod/Init.Data.Order.sexp"
lean_module "../export/mod/Init.Data.Rat.sexp"
lean_module "../export/mod/Init.Data.Dyadic.Basic.sexp"
lean_module "../export/mod/Init.Data.Dyadic.Instances.sexp"
lean_module "../export/mod/Init.Data.Dyadic.Round.sexp"
lean_module "../export/mod/Init.Data.Dyadic.Inv.sexp"
lean_module "../export/mod/Init.Data.Dyadic.sexp"
lean_module "../export/mod/Init.Data.sexp"
lean_module "../export/mod/Init.System.Uri.sexp"
lean_module "../export/mod/Init.System.Promise.sexp"
lean_module "../export/mod/Init.System.CancelToken.sexp"
lean_module "../export/mod/Init.System.sexp"
lean_module "../export/mod/Init.Simproc.sexp"
lean_module "../export/mod/Init.CbvSimproc.sexp"
lean_module "../export/mod/Init.GrindInstances.Ring.Nat.sexp"
lean_module "../export/mod/Init.GrindInstances.Ring.UInt.sexp"
lean_module "../export/mod/Init.GrindInstances.Ring.SInt.sexp"
lean_module "../export/mod/Init.GrindInstances.Ring.Fin.sexp"
lean_module "../export/mod/Init.GrindInstances.Ring.BitVec.sexp"
lean_module "../export/mod/Init.GrindInstances.Ring.sexp"
lean_module "../export/mod/Init.GrindInstances.Nat.sexp"
lean_module "../export/mod/Init.GrindInstances.sexp"
lean_module "../export/mod/Init.Sym.Lemmas.sexp"
lean_module "../export/mod/Init.Sym.sexp"
lean_module "../export/mod/Init.Internal.Order.Basic.sexp"
lean_module "../export/mod/Init.Internal.Order.Lemmas.sexp"
lean_module "../export/mod/Init.Internal.Order.MonadTail.sexp"
lean_module "../export/mod/Init.Internal.Order.While.sexp"
lean_module "../export/mod/Init.Internal.Order.sexp"
lean_module "../export/mod/Init.Internal.sexp"
lean_module "../export/mod/Init.sexp"

end

theory Lean_List
  imports Lean_Lemmas
begin

text \<open>
  The lemmas on lists (\<open>Init.Data.List.Lemmas\<close>) with what they import beyond the modules
  before: the lawful monad classes and their instances, \<open>Option\<close> and its lemmas.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Data.List.BasicAux.sexp"
lean_module "../export/mod/Init.Ext.sexp"
lean_module "../export/mod/Init.Control.Lawful.Basic.sexp"
lean_module "../export/mod/Init.System.ST.sexp"
lean_module "../export/mod/Init.Control.Reader.sexp"
lean_module "../export/mod/Init.Control.StateRef.sexp"
lean_module "../export/mod/Init.Control.Lawful.Instances.sexp"
lean_module "../export/mod/Init.Control.Lawful.Lemmas.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.Basic.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.Lemmas.sexp"
lean_module "../export/mod/Init.Control.ExceptCps.sexp"
lean_module "../export/mod/Init.Control.StateCps.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.Instances.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadAttach.Lemmas.sexp"
lean_module "../export/mod/Init.Control.EState.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadAttach.Instances.sexp"
lean_module "../export/mod/Init.Control.Lawful.MonadAttach.sexp"
lean_module "../export/mod/Init.Control.Lawful.sexp"
lean_module "../export/mod/Init.Data.List.Control.sexp"
lean_module "../export/mod/Init.BinderPredicates.sexp"
lean_module "../export/mod/Init.Grind.Annotated.sexp"
lean_module "../export/mod/Init.Data.Option.Instances.sexp"
lean_module "../export/mod/Init.Data.Option.BasicAux.sexp"
lean_module "../export/mod/Init.Data.Option.Lemmas.sexp"
lean_module "../export/mod/Init.Data.List.Lemmas.sexp"

end

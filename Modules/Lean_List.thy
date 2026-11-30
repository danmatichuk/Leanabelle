theory Lean_List
  imports Lean_Lemmas
begin

text \<open>
  The lemmas on lists (\<open>Init.Data.List.Lemmas\<close>) with what they import beyond the modules
  before: the lawful monad classes and their instances, \<open>Option\<close> and its lemmas.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_plan "../plans/Init.Data.List.BasicAux.plan"
lean_module "../export/mod/Init.Data.List.BasicAux.sexp"
lean_plan "../plans/Init.Ext.plan"
lean_module "../export/mod/Init.Ext.sexp"
lean_plan "../plans/Init.Control.Lawful.Basic.plan"
lean_module "../export/mod/Init.Control.Lawful.Basic.sexp"
lean_plan "../plans/Init.System.ST.plan"
lean_module "../export/mod/Init.System.ST.sexp"
lean_plan "../plans/Init.Control.Reader.plan"
lean_module "../export/mod/Init.Control.Reader.sexp"
lean_plan "../plans/Init.Control.StateRef.plan"
lean_module "../export/mod/Init.Control.StateRef.sexp"
lean_plan "../plans/Init.Control.Lawful.Instances.plan"
lean_module "../export/mod/Init.Control.Lawful.Instances.sexp"
lean_plan "../plans/Init.Control.Lawful.Lemmas.plan"
lean_module "../export/mod/Init.Control.Lawful.Lemmas.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadLift.Basic.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.Basic.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadLift.Lemmas.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.Lemmas.sexp"
lean_plan "../plans/Init.Control.ExceptCps.plan"
lean_module "../export/mod/Init.Control.ExceptCps.sexp"
lean_plan "../plans/Init.Control.StateCps.plan"
lean_module "../export/mod/Init.Control.StateCps.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadLift.Instances.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.Instances.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadLift.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadLift.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadAttach.Lemmas.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadAttach.Lemmas.sexp"
lean_plan "../plans/Init.Control.EState.plan"
lean_module "../export/mod/Init.Control.EState.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadAttach.Instances.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadAttach.Instances.sexp"
lean_plan "../plans/Init.Control.Lawful.MonadAttach.plan"
lean_module "../export/mod/Init.Control.Lawful.MonadAttach.sexp"
lean_plan "../plans/Init.Control.Lawful.plan"
lean_module "../export/mod/Init.Control.Lawful.sexp"
lean_plan "../plans/Init.Data.List.Control.plan"
lean_module "../export/mod/Init.Data.List.Control.sexp"
lean_plan "../plans/Init.BinderPredicates.plan"
lean_module "../export/mod/Init.BinderPredicates.sexp"
lean_plan "../plans/Init.Grind.Annotated.plan"
lean_module "../export/mod/Init.Grind.Annotated.sexp"
lean_plan "../plans/Init.Data.Option.Instances.plan"
lean_module "../export/mod/Init.Data.Option.Instances.sexp"
lean_plan "../plans/Init.Data.Option.BasicAux.plan"
lean_module "../export/mod/Init.Data.Option.BasicAux.sexp"
lean_plan "../plans/Init.Data.Option.Lemmas.plan"
lean_module "../export/mod/Init.Data.Option.Lemmas.sexp"
lean_plan "../plans/Init.Data.List.Lemmas.plan"
lean_module "../export/mod/Init.Data.List.Lemmas.sexp"

end

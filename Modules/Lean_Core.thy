theory Lean_Core
  imports Lean_Prelude
begin

text \<open>
  The modules up to \<open>Init.Core\<close>. Modules of notation and tactics are skipped: nothing that is
  ported depends on them.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Coe.sexp"
lean_module "../export/mod/Init.Notation.sexp"
lean_module "../export/mod/Init.Tactics.sexp"
lean_module "../export/mod/Init.SizeOf.sexp"
lean_module "../export/mod/Init.Core.sexp"

end

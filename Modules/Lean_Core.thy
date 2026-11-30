theory Lean_Core
  imports Lean_Prelude
begin

text \<open>
  The modules up to \<open>Init.Core\<close>. Modules of notation and tactics are skipped: nothing that is
  ported depends on them.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Coe\<close> "../export/mod/Init.Coe.sexp" "../plans/Init.Coe.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Notation\<close> "../export/mod/Init.Notation.sexp" "../plans/Init.Notation.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Tactics\<close> "../export/mod/Init.Tactics.sexp" "../plans/Init.Tactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_SizeOf\<close> "../export/mod/Init.SizeOf.sexp" "../plans/Init.SizeOf.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Core\<close> "../export/mod/Init.Core.sexp" "../plans/Init.Core.plan"\<close>

end

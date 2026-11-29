theory Lean_Core
  imports Lean_Prelude
begin

text \<open>
  The modules up to \<open>Init.Core\<close>. Modules of notation and tactics are skipped: nothing that is
  ported depends on them.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load \<^binding>\<open>Init_Coe\<close> "../export/mod/Init.Coe.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_SizeOf\<close> "../export/mod/Init.SizeOf.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_Core\<close> "../export/mod/Init.Core.sexp"\<close>

end

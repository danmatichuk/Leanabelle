theory Lean_Prelude
  imports CIC_Port.CIC_Module
begin

text \<open>
  The first module of Lean's library, as the first links of the chain (\<open>lean_module.ML\<close>).
  The module files are written by \<open>lean/Modules.lean\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Prelude\<close> "../export/mod/Init.Prelude.sexp" "../plans/Init.Prelude.plan"\<close>

end

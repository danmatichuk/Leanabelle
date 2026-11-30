theory Lean_Prelude
  imports CIC_Port.CIC_Module
begin

text \<open>
  The first module of Lean's library, as the first links of the chain (\<open>lean_module.ML\<close>).
  The module files are written by \<open>lean/Modules.lean\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

text \<open>
  Smaller batches than usual: the equation of \<open>Lean.Syntax.rec\<close> at \<open>Lean.Syntax.node\<close> (through
  the casts of a nested type, \<open>ImplGen.implFamily\<close>) takes long, and a large batch with it is a
  long evaluation on one thread (35.9 s for the module with the usual size, 21.5 s so).
\<close>
declare [[lean_plan_batch_size = 30000]]
lean_plan "../plans/Init.Prelude.plan"
lean_module "../export/mod/Init.Prelude.sexp"
declare [[lean_plan_batch_size = 120000]]

end

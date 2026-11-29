theory Test_Module_Skip
  imports CIC_Port.CIC_Module
begin

text \<open>
  The module loader without proofs (\<open>lean_skip_proofs\<close>), on the slice of \<open>Init.Prelude\<close> of
  \<open>Test_Module\<close>: only the declarations with public names and what their statements and bodies
  refer to; definitions are checked, theorems are taken by their statements, on the word of
  the oracle \<open>lean_skip_proofs\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module_skip.log", lean_skip_proofs]]

text \<open>With the plan of the full mode, so that the same declarations are kept.\<close>
local_setup \<open>
  Lean_Module.load_plan \<^binding>\<open>Sample\<close> "../export/prelude_sample.sexp"
    "../plans/prelude_sample.plan"\<close>

thm Sample_inv
thm_oracles Sample_inv

local_setup \<open>fn lthy => Lean_Setup.chain \<^binding>\<open>S\<close> (#inv (Lean_Module.current lthy)) lthy\<close>

thm S_connectives

end

theory Test_Module
  imports CIC_Port.CIC_Module
begin

text \<open>
  The module loader (\<open>lean_module.ML\<close>) on a slice of \<open>Init.Prelude\<close>:
  \<open>export/prelude_sample.sexp\<close>, written by \<open>lean/ModuleSample.lean\<close>, has one of each kind of
  declaration, with what they depend on: 250 constants. The declarations are checked in batches
  and become a chain of environments in which theorems are kept by their statements only; the
  result is the theorem that the model of the chain is valid.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module_sample.log"]]

text \<open>
  With a plan: the file lists the declarations to keep, so that the search for what checks is
  skipped. Without the file, the search is done and the file is written.
\<close>
local_setup \<open>
  Lean_Module.load_plan \<^binding>\<open>Sample\<close> "../export/prelude_sample.sexp"
    "../plans/prelude_sample.plan"\<close>

thm Sample_inv

text \<open>The connectives of this environment, for porting from it.\<close>
local_setup \<open>fn lthy => Lean_Setup.chain \<^binding>\<open>S\<close> (#inv (Lean_Module.current lthy)) lthy\<close>

thm S_connectives

end

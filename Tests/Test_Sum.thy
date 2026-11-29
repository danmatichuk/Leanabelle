theory Test_Sum
  imports CIC_Port.CIC_Module
begin

text \<open>
  Types with several constructors: a slice of \<open>Init.Prelude\<close> (\<open>lean/SumSample.lean\<close>) with
  \<open>Option\<close>, \<open>Except\<close>, \<open>EStateM.Result\<close> and \<open>Empty\<close>, whose implementations
  \<open>lean/ImplGen.lean\<close> generates (pairs of the number of a constructor and its fields), and
  definitions and theorems that compute with their recursors. With proofs.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module_sum.log", lean_skip_proofs = false]]

local_setup \<open>
  Lean_Module.load_plan \<^binding>\<open>Sum\<close> "../export/sum_sample.sexp" "../plans/sum_sample.plan"\<close>

thm Sum_inv

end

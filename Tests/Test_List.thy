theory Test_List
  imports CIC_Port.CIC_Module
begin

text \<open>
  \<open>List\<close>, a type that is recursive in one argument: a slice of \<open>Init.Prelude\<close>
  (\<open>lean/ListSample.lean\<close>) with functions by recursion on lists and what the equation
  compiler derives for them. The implementation is generated (\<open>ImplGen.implLinearRec\<close>: a list
  is its length with the tuple of its elements); how \<open>List.rec\<close> computes at the constructors is
  recorded as rules by equations (\<open>s_rule\<close>). With proofs.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module_list.log", lean_skip_proofs = false]]

local_setup \<open>
  Lean_Module.load_plan \<^binding>\<open>L\<close> "../export/list_sample.sexp" "../plans/list_sample.plan"\<close>

thm L_inv

end

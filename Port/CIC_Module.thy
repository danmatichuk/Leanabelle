theory CIC_Module
  imports CIC_Axioms CIC_Wire
begin

text \<open>Lean modules as a chain of environments, each compiled once (\<open>lean_module.ML\<close>).\<close>

text \<open>\<open>funext\<close> holds in every model of the base, since functions there are extensional.\<close>
lemma funext_holds_inv:
  assumes "inv M C" "Rep_tm ty = funext_ty"
  shows "0 \<in> elts (sem M \<sigma> \<rho> ty)"
  using funext_holds[OF inv_base_vals[OF assms(1)], of \<sigma> \<rho>] assms(2) by (simp add: sem_rep)

ML_file \<open>lean_module.ML\<close>

end

theory CIC_Module
  imports CIC_Axioms CIC_Wire CIC_Acc_Port Code_Senv_Mapping
begin

text \<open>Lean modules as a chain of environments, each compiled once (\<open>lean_module.ML\<close>).\<close>

text \<open>\<open>funext\<close> holds in every model of the base, since functions there are extensional.\<close>
lemma funext_holds_inv:
  assumes "inv M C" "Rep_tm ty = funext_ty"
  shows "0 \<in> elts (sem M \<sigma> \<rho> ty)"
  using funext_holds[OF inv_base_vals[OF assms(1)], of \<sigma> \<rho>] assms(2) by (simp add: sem_rep)

text \<open>
  Operations on natural numbers. A constant of the model that is described by a function of
  HOL, which is one of the operations, is that operation on literals: what \<open>inv_natop\<close> asks
  for. The loader gets the description by porting the constant, and that it is the operation
  from the equations of \<open>lean/Impl.lean\<close> (\<open>ImplAux.NatOp\<close>) with the lemmas of \<open>CIC_Axioms\<close>.
\<close>
lemma some_neq_None: "(case x of None \<Rightarrow> False | Some y \<Rightarrow> True) \<Longrightarrow> x \<noteq> None"
  by (cases x) simp_all

lemma nat_op_eqs:
  "(+) = nat_op OAdd" "(-) = nat_op OSub" "(*) = nat_op OMul" "(^) = nat_op OPow"
  by (intro HOL.ext; simp)+

lemma natop_emb:
  assumes e: "EMB v (aPi \<omega> (\<lambda>_. aPi \<omega> (\<lambda>_. \<omega>)))
      (efun \<omega> ord_of_nat (efun \<omega> ord_of_nat ord_of_nat)) f"
    and f: "f = g" and g: "g = nat_op opn" and bv: "base_vals M"
  shows "aapp (aapp v (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
    m_lit M (literal.Nat (nat_op opn m n))"
proof -
  have l: "EMB (m_lit M (literal.Nat k)) \<omega> ord_of_nat k" for k
    using bv by (simp add: EMB_def base_vals_def tyemb_nat)
  from EMB_app[OF EMB_app[OF e l tyemb_fun[OF tyemb_nat tyemb_nat]] l tyemb_nat]
  show ?thesis using bv by (simp add: EMB_def base_vals_def f g)
qed

ML_file \<open>lean_module.ML\<close>

end

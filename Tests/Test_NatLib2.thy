theory Test_NatLib2
  imports CIC_Port.CIC_Axioms
begin

text \<open>
  \<open>export/natlib2.sexp\<close>, written by \<open>lean/NatLib2.lean\<close>: two theorems of Lean's library whose
  proofs use \<open>True\<close>, \<open>Iff\<close> and the axiom \<open>propext\<close>. The two types are implemented on the Lean
  side; the axiom is added in a step of its own, between the items before and after it.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>NatLib2\<close> (Path.explode "../export/natlib2.sexp")\<close>

definition "n2_pre = takeWhile (\<lambda>d. fst d \<noteq> (Name STR ''propext'')) NatLib2_decls"
definition "n2_post = tl (dropWhile (\<lambda>d. fst d \<noteq> (Name STR ''propext'')) NatLib2_decls)"

definition "n2_items1 = items_from NatLib2 NatLib2_decls n2_pre"
definition "n2_items2 = items_from NatLib2 NatLib2_decls n2_post"
definition "n2_ax = adecl_of NatLib2 NatLib2_decls (Name STR ''propext'')"

definition "n2_env1 = foldl ext_item base_senv n2_items1"
definition "n2_model1 = foldl add_item base_model n2_items1"
definition "n2_env2 = ext_ax n2_env1 n2_ax"
definition "n2_model2 = add_ax n2_model1 n2_ax"
definition "n2_env = foldl ext_item n2_env2 n2_items2"
definition "n2_model = foldl add_item n2_model2 n2_items2"

section \<open>Before the axiom\<close>

lemma n2_ok1: "ok_items base_senv n2_items1"
  by eval

lemma n2_inv1: "inv n2_model1 n2_env1"
  unfolding n2_model1_def n2_env1_def using n2_ok1 by (rule inv_port_items)

section \<open>The axiom\<close>

lemma n2_ok_ax: "ok_ax n2_env1 n2_ax"
  by eval

local_setup \<open>Lean_Port.value @{thm n2_inv1} "Iff" \<^binding>\<open>n2_iff\<close>\<close>
local_setup \<open>Lean_Port.eval_eq \<^binding>\<open>n2_ax_ty\<close> \<^term>\<open>Rep_tm (snd (snd n2_ax))\<close>\<close>

lemma n2_iffV: "m_const n2_model1 (Name STR ''Iff'') [] = iffV"
  by (simp add: n2_iff iffV_def sortV_def)

lemma n2_ax_holds: "0 \<in> elts (sem n2_model1 \<sigma> \<rho> (snd (snd n2_ax)))"
  using propext_holds
  by (simp add: sem_rep n2_ax_ty n2_iffV inv_base_consts[OF n2_inv1] sortV_def)

lemma n2_inv2: "inv n2_model2 n2_env2"
  unfolding n2_model2_def n2_env2_def using n2_inv1 n2_ok_ax n2_ax_holds by (rule inv_ax')

section \<open>After the axiom\<close>

lemma n2_ok2: "ok_items n2_env2 n2_items2"
  by eval

lemma n2_inv: "inv n2_model n2_env"
  unfolding n2_model_def n2_env_def using n2_inv2 n2_ok2 by (rule inv_items)

section \<open>In HOL\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm n2_inv}
     [(Constant, "nadd", \<^binding>\<open>nadd\<close>), (Constant, "nmul", \<^binding>\<open>nmul\<close>),
      (Constant, "nsub", \<^binding>\<open>nsub\<close>), (Constant, "npred", \<^binding>\<open>npred\<close>),
      (Theorem, "nadd_zero", \<^binding>\<open>nadd_zero\<close>), (Theorem, "nadd_succ", \<^binding>\<open>nadd_succ\<close>),
      (Theorem, "nmul_zero", \<^binding>\<open>nmul_zero\<close>), (Theorem, "nmul_succ", \<^binding>\<open>nmul_succ\<close>),
      (Theorem, "npred_zero", \<^binding>\<open>npred_zero\<close>), (Theorem, "npred_succ", \<^binding>\<open>npred_succ\<close>),
      (Theorem, "nsub_zero", \<^binding>\<open>nsub_zero\<close>), (Theorem, "nsub_succ", \<^binding>\<open>nsub_succ\<close>),
      (Theorem, "nmul_assoc", \<^binding>\<open>nmul_assoc\<close>),
      (Theorem, "nadd_sub_cancel", \<^binding>\<open>nadd_sub_cancel\<close>)]
  end
\<close>

lemma nadd_eq: "nadd n m = n + m"
  by (induction m) (simp_all add: nadd_zero nadd_succ)

lemma nmul_eq: "nmul n m = n * m"
  by (induction m) (simp_all add: nmul_zero nmul_succ nadd_eq)

lemma npred_eq: "npred n = n - 1"
  by (cases n) (simp_all add: npred_zero npred_succ)

lemma nsub_eq: "nsub n m = n - m"
  by (induction m) (simp_all add: nsub_zero nsub_succ npred_eq)

text \<open>The theorems of Lean's library, as statements about HOL's operations.\<close>
lemmas lean_nat2 = nmul_assoc[unfolded nmul_eq] nadd_sub_cancel[unfolded nadd_eq nsub_eq]

thm lean_nat2

end

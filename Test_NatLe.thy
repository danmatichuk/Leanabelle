theory Test_NatLe
  imports CIC_Axioms
begin

text \<open>
  \<open>export/natle.sexp\<close>, written by \<open>lean/NatLe.lean\<close>: theorems about the order on \<open>Nat\<close>.
  \<open>Nat.le\<close> is an inductive predicate; it is implemented on the Lean side.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>NatLe\<close> (Path.explode "export/natle.sexp")\<close>

definition "le_all = items_of NatLe NatLe_decls"
definition "le_sorted = sort_items (length le_all) base_name_list le_all"
definition "le_items = fst le_sorted"

definition "le_env = foldl ext_item base_senv le_items"
definition "le_model = foldl add_item base_model le_items"

lemma le_placed: "snd le_sorted = []"
  by eval

lemma le_ok: "ok_items base_senv le_items"
  by eval

lemma le_inv: "inv le_model le_env"
  unfolding le_model_def le_env_def using le_ok by (rule inv_port_items)

section \<open>In HOL\<close>

lemma sortV_0: "sortV 0 = Props"
  by (simp add: sortV_def)

local_setup \<open>Lean_Port.value @{thm le_inv} "Or" \<^binding>\<open>le_or\<close>\<close>

lemma le_Or [lean_emb]:
  "PRP A p \<Longrightarrow> PRP B q \<Longrightarrow> PRP (aapp (aapp (m_const le_model ''Or'' []) A) B) (p \<or> q)"
  using orV_PRP[of A p B q] by (simp add: le_or sortV_0 orV_def)

local_setup \<open>
  let open Lean_Port in
    port @{thm le_inv}
     [(Constant, "nle", \<^binding>\<open>nle\<close>),
      (Theorem, "nle_refl", \<^binding>\<open>nle_refl\<close>), (Theorem, "nle_step", \<^binding>\<open>nle_step\<close>),
      (Theorem, "nle_zero", \<^binding>\<open>nle_zero\<close>), (Theorem, "nle_succ", \<^binding>\<open>nle_succ\<close>),
      (Theorem, "nle_trans", \<^binding>\<open>nle_trans\<close>),
      (Theorem, "nle_antisymm", \<^binding>\<open>nle_antisymm\<close>),
      (Theorem, "nle_total", \<^binding>\<open>nle_total\<close>)]
  end
\<close>

thm nle_refl nle_step nle_zero nle_succ

text \<open>Lean's order is HOL's, by the constructors and their inversions.\<close>
lemma nle_eq: "nle n m = (n \<le> m)"
proof
  show "nle n m \<Longrightarrow> n \<le> m"
  proof (induction m)
    case 0
    then show ?case using nle_zero by simp
  next
    case (Suc m)
    from nle_succ[OF Suc.prems] Suc.IH show ?case by auto
  qed
  show "n \<le> m \<Longrightarrow> nle n m"
    by (induction m) (auto simp: le_Suc_eq intro: nle_refl nle_step)
qed

text \<open>The theorems of Lean's library, as statements about HOL's order.\<close>
lemmas lean_le = nle_trans[unfolded nle_eq] nle_antisymm[unfolded nle_eq] nle_total[unfolded nle_eq]

thm lean_le

end

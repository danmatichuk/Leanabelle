theory Test_Setup
  imports CIC_Axioms
begin

text \<open>
  Porting with the setup done in one step (\<open>lean_setup.ML\<close>): import, check, the axiom
  \<open>propext\<close> where it occurs, and the rules for the connectives.
\<close>

section \<open>The order on \<open>Nat\<close>\<close>

text \<open>
  \<open>export/natle.sexp\<close>, written by \<open>lean/NatLe.lean\<close>. \<open>Nat.le\<close> is an inductive predicate; it is
  implemented on the Lean side (\<open>lean/Impl.lean\<close>).
\<close>

local_setup \<open>Lean_Setup.setup \<^binding>\<open>Le\<close> "export/natle.sexp"\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm Le_inv}
     [(Constant, "nle", \<^binding>\<open>nle\<close>),
      (Theorem, "nle_refl", \<^binding>\<open>nle_refl\<close>), (Theorem, "nle_step", \<^binding>\<open>nle_step\<close>),
      (Theorem, "nle_zero", \<^binding>\<open>nle_zero\<close>), (Theorem, "nle_succ", \<^binding>\<open>nle_succ\<close>),
      (Theorem, "nle_trans", \<^binding>\<open>nle_trans\<close>),
      (Theorem, "nle_antisymm", \<^binding>\<open>nle_antisymm\<close>),
      (Theorem, "nle_total", \<^binding>\<open>nle_total\<close>)]
  end
\<close>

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

section \<open>Statements with connectives and quantifiers\<close>

text \<open>
  \<open>export/natlib4.sexp\<close>, written by \<open>lean/NatLib4.lean\<close>. The proofs use \<open>And\<close>, \<open>Or\<close>, \<open>Exists\<close>,
  \<open>HEq\<close>, recursors of structures, and the axiom \<open>propext\<close>.
\<close>

local_setup \<open>Lean_Setup.setup \<^binding>\<open>N4\<close> "export/natlib4.sexp"\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm N4_inv}
     [(Constant, "nadd", \<^binding>\<open>nadd\<close>), (Constant, "nmul", \<^binding>\<open>nmul\<close>),
      (Theorem, "nadd_zero", \<^binding>\<open>nadd_zero\<close>), (Theorem, "nadd_succ", \<^binding>\<open>nadd_succ\<close>),
      (Theorem, "nmul_zero", \<^binding>\<open>nmul_zero\<close>), (Theorem, "nmul_succ", \<^binding>\<open>nmul_succ\<close>),
      (Theorem, "nsucc_inj", \<^binding>\<open>nsucc_inj\<close>),
      (Theorem, "nadd_left_cancel", \<^binding>\<open>nadd_left_cancel\<close>),
      (Theorem, "nmul_eq_zero", \<^binding>\<open>nmul_eq_zero\<close>),
      (Theorem, "nexists_eq_succ", \<^binding>\<open>nexists_eq_succ\<close>),
      (Theorem, "nand_swap", \<^binding>\<open>nand_swap\<close>),
      (Theorem, "nadd_eq_zero", \<^binding>\<open>nadd_eq_zero\<close>)]
  end
\<close>

lemma nadd_eq: "nadd n m = n + m"
  by (induction m) (simp_all add: nadd_zero nadd_succ)

lemma nmul_eq: "nmul n m = n * m"
  by (induction m) (simp_all add: nmul_zero nmul_succ nadd_eq)

text \<open>The theorems of Lean's library, as statements about HOL's operations.\<close>
lemmas lean_nat4 =
  nsucc_inj nadd_left_cancel[unfolded nadd_eq] nmul_eq_zero[unfolded nmul_eq]
  nexists_eq_succ nand_swap nadd_eq_zero[unfolded nadd_eq]

thm lean_nat4

end

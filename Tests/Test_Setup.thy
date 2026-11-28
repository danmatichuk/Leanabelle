theory Test_Setup
  imports CIC_Port.CIC_Axioms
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

local_setup \<open>Lean_Setup.setup \<^binding>\<open>Le\<close> "../export/natle.sexp"\<close>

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

local_setup \<open>Lean_Setup.setup \<^binding>\<open>N4\<close> "../export/natlib4.sexp"\<close>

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

section \<open>Type classes in \<open>Prop\<close>, and \<open>funext\<close>\<close>

text \<open>
  \<open>export/natlib5.sexp\<close>, written by \<open>lean/NatLib5.lean\<close>. The proofs go through type classes
  that are structures in \<open>Prop\<close>; their implementations are generated on the Lean side
  (\<open>lean/ImplGen.lean\<close>). One theorem (\<open>forall_congr\<close>) uses \<open>funext\<close>, which the setup adds as an
  axiom that holds in the model.
\<close>

local_setup \<open>Lean_Setup.setup \<^binding>\<open>N5\<close> "../export/natlib5.sexp"\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm N5_inv}
     [(Constant, "nle", \<^binding>\<open>nle5\<close>), (Constant, "nlt", \<^binding>\<open>nlt\<close>),
      (Constant, "nadd", \<^binding>\<open>nadd5\<close>),
      (Theorem, "nlt_def", \<^binding>\<open>nlt_dest\<close>), (Theorem, "nlt_intro", \<^binding>\<open>nlt_intro\<close>),
      (Theorem, "nle_refl", \<^binding>\<open>nle5_refl\<close>), (Theorem, "nle_step", \<^binding>\<open>nle5_step\<close>),
      (Theorem, "nle_zero", \<^binding>\<open>nle5_zero\<close>), (Theorem, "nle_succ", \<^binding>\<open>nle5_succ\<close>),
      (Theorem, "nadd_zero", \<^binding>\<open>nadd5_zero\<close>), (Theorem, "nadd_succ", \<^binding>\<open>nadd5_succ\<close>),
      (Theorem, "nlt_irrefl", \<^binding>\<open>nlt_irrefl\<close>), (Theorem, "nlt_trans", \<^binding>\<open>nlt_trans\<close>),
      (Theorem, "nle_of_lt", \<^binding>\<open>nle_of_lt\<close>), (Theorem, "nlt_or_ge", \<^binding>\<open>nlt_or_ge\<close>),
      (Theorem, "nadd_le_add", \<^binding>\<open>nadd_le_add\<close>),
      (Theorem, "nle_antisymm_iff", \<^binding>\<open>nle_antisymm_iff\<close>),
      (Theorem, "nforall_congr", \<^binding>\<open>nforall_congr\<close>)]
  end
\<close>

lemma nle5_eq: "nle5 n m = (n \<le> m)"
proof
  show "nle5 n m \<Longrightarrow> n \<le> m"
  proof (induction m)
    case 0
    then show ?case using nle5_zero by simp
  next
    case (Suc m)
    from nle5_succ[OF Suc.prems] Suc.IH show ?case by auto
  qed
  show "n \<le> m \<Longrightarrow> nle5 n m"
    by (induction m) (auto simp: le_Suc_eq intro: nle5_refl nle5_step)
qed

lemma nlt_eq: "nlt n m = (n < m)"
  using nlt_dest[of n m] nlt_intro[of n m] by (auto simp: nle5_eq)

lemma nadd5_eq: "nadd5 n m = n + m"
  by (induction m) (simp_all add: nadd5_zero nadd5_succ)

text \<open>The theorems of Lean's library, as statements about HOL's order and addition.\<close>
lemmas lean_nat5 =
  nlt_irrefl[unfolded nlt_eq] nlt_trans[unfolded nlt_eq] nle_of_lt[unfolded nlt_eq nle5_eq]
  nlt_or_ge[unfolded nlt_eq nle5_eq] nadd_le_add[unfolded nle5_eq nadd5_eq]
  nle_antisymm_iff[unfolded nle5_eq]

thm lean_nat5

text \<open>A statement about predicates, with equations between propositions.\<close>
thm nforall_congr

end

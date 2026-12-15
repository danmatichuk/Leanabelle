theory CIC_W_Copy
  imports CIC_Base.CIC_Sets
begin

text \<open>
  What the axioms of \<open>CIC_Sets\<close> (\<open>U_trans\<close>, \<open>U_step\<close>, \<open>U_omega\<close>, \<open>U_Pi\<close>, \<open>U_Sigma\<close>) give
  about W-types: the set of trees \<open>wset A B\<close> is small, and a copy of it, \<open>wcopy A B\<close>, is in
  \<open>U n\<close> when \<open>A\<close> and every \<open>B a\<close> are. \<open>CIC_W\<close> models W-types on that copy.
\<close>

inductive_set wset :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V set" for A B where
  wI: "a \<in> elts A \<Longrightarrow> f = alam (B a) (aapp f) \<Longrightarrow> (\<And>b. b \<in> elts (B a) \<Longrightarrow> aapp f b \<in> wset A B) \<Longrightarrow>
       vpair a f \<in> wset A B"

section \<open>The approximations \<open>P\<^sup>k 1\<close> of the polynomial functor, and truncation of trees\<close>

primrec Pk :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> nat \<Rightarrow> V" where
  "Pk A B 0 = 1"
| "Pk A B (Suc k) = VSigma A (\<lambda>a. aPi (B a) (\<lambda>_. Pk A B k))"

primrec trunc :: "(V \<Rightarrow> V) \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V" where
  "trunc B 0 t = 0"
| "trunc B (Suc k) t = vpair (vfst t) (alam (B (vfst t)) (\<lambda>b. trunc B k (aapp (vsnd t) b)))"

lemma one_in_U: "1 \<in> elts (U n)"
  using Props_in_U U_elem by (metis elts_Props insertCI)

lemma zero_in_U: "0 \<in> elts (U n)"
  using Props_in_U U_elem by (metis elts_Props insertCI)

lemma omega_in_U: "\<omega> \<in> elts (U n)"
  using U_omega U_mem_mono by blast

lemma Pk_U:
  assumes "A \<in> elts (U n)" "\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)"
  shows "Pk A B k \<in> elts (U n)"
  by (induction k) (simp_all add: one_in_U assms U_Sigma U_Pi)

lemma trunc_mem: "t \<in> wset A B \<Longrightarrow> trunc B k t \<in> elts (Pk A B k)"
proof (induction k arbitrary: t)
  case 0
  then show ?case by simp
next
  case (Suc k)
  from Suc.prems show ?case
  proof cases
    case (wI a f)
    then show ?thesis using Suc.IH by (auto intro!: aPi_I)
  qed
qed

lemma trunc_inj:
  assumes "t \<in> wset A B" "t' \<in> wset A B" "\<And>k. trunc B k t = trunc B k t'"
  shows "t = t'"
  using assms
proof (induction arbitrary: t' rule: wset.induct)
  case (wI a f)
  from wI.prems(1) obtain a' f' where t': "t' = vpair a' f'" "a' \<in> elts A"
    "f' = alam (B a') (aapp f')" "\<And>b. b \<in> elts (B a') \<Longrightarrow> aapp f' b \<in> wset A B"
    by cases auto
  have eq: "\<And>k. alam (B a) (\<lambda>b. trunc B k (aapp f b)) = alam (B a') (\<lambda>b. trunc B k (aapp f' b))"
    and aa: "a = a'"
    using wI.prems(2)[of "Suc _"] t'(1) by auto
  have "aapp f b = aapp f' b" if b: "b \<in> elts (B a)" for b
  proof (rule wI.IH[OF b])
    show "aapp f' b \<in> wset A B" using t'(4) b aa by simp
    fix k show "trunc B k (aapp f b) = trunc B k (aapp f' b)"
      using arg_cong[OF eq[of k], of "\<lambda>g. aapp g b"] b aa by simp
  qed
  then have "f = f'"
    using wI.hyps(2) t'(3) aa by (metis alam_cong)
  then show ?case using t'(1) aa by simp
qed

section \<open>An injection of the trees into a set in the universe\<close>

text \<open>The sequence of truncations: an element of \<open>\<Pi> k \<in> \<omega>. P\<^sup>k 1\<close>, the set in which the
  final coalgebra (M-type) is the subset of the coherent sequences. Coherence is not needed here.\<close>
definition code :: "(V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V" where
  "code B t = alam \<omega> (\<lambda>i. trunc B (inv ord_of_nat i) t)"

definition Mseq :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V" where
  "Mseq A B = aPi \<omega> (\<lambda>i. Pk A B (inv ord_of_nat i))"

lemma inv_ord_of_nat [simp]: "inv ord_of_nat (ord_of_nat k) = k"
  by (simp add: inj_ord_of_nat)

lemma Mseq_U:
  "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow> Mseq A B \<in> elts (U n)"
  unfolding Mseq_def by (intro U_Pi omega_in_U Pk_U)

lemma code_mem: "t \<in> wset A B \<Longrightarrow> code B t \<in> elts (Mseq A B)"
  unfolding code_def Mseq_def by (intro aPi_I) (auto simp: elts_\<omega> trunc_mem)

lemma code_inj: "inj_on (code B) (wset A B)"
proof (rule inj_onI)
  fix t t' assume t: "t \<in> wset A B" and t': "t' \<in> wset A B" and eq: "code B t = code B t'"
  show "t = t'"
  proof (rule trunc_inj[OF t t'])
    fix k
    from arg_cong[OF eq, of "\<lambda>g. aapp g (ord_of_nat k)"]
    show "trunc B k t = trunc B k t'" by (simp add: code_def)
  qed
qed

theorem small_wset: "small (wset A B)"
proof -
  have "code B ` wset A B \<subseteq> elts (Mseq A B)" using code_mem by blast
  then have "small (code B ` wset A B)" by (rule down)
  with code_inj show ?thesis by simp
qed

section \<open>A copy of the trees in the universe\<close>

text \<open>
  Separation by tagging: \<open>VSigma X (\<lambda>x. if x \<in> S then 1 else 0)\<close> is the set of the \<open>\<langle>x, 0\<rangle>\<close>
  with \<open>x \<in> S\<close>, for any \<open>S\<close>; so a set that injects into an element of a universe has a copy
  there.
\<close>
definition tag :: "V \<Rightarrow> V set \<Rightarrow> V" where
  "tag X S = VSigma X (\<lambda>x. if x \<in> S then 1 else 0)"

lemma elts_tag: "elts (tag X S) = (\<lambda>x. vpair x 0) ` (elts X \<inter> S)"
  by (auto simp: tag_def elts_VSigma split: if_split_asm)

lemma tag_U: "X \<in> elts (U n) \<Longrightarrow> tag X S \<in> elts (U n)"
  unfolding tag_def by (intro U_Sigma) (auto simp: one_in_U zero_in_U)

lemma copy_U:
  assumes X: "X \<in> elts (U n)" and inj: "inj_on h S" and h: "h ` S \<subseteq> elts X"
  shows "tag X (h ` S) \<in> elts (U n)" "bij_betw (\<lambda>s. vpair (h s) 0) S (elts (tag X (h ` S)))"
proof -
  show "tag X (h ` S) \<in> elts (U n)" by (rule tag_U[OF X])
  have "elts (tag X (h ` S)) = (\<lambda>s. vpair (h s) 0) ` S"
    using h by (auto simp: elts_tag)
  moreover have "inj_on (\<lambda>s. vpair (h s) 0) S"
    using inj by (auto simp: inj_on_def)
  ultimately show "bij_betw (\<lambda>s. vpair (h s) 0) S (elts (tag X (h ` S)))"
    by (simp add: bij_betw_def)
qed

definition wcopy :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V" where
  "wcopy A B = tag (Mseq A B) (code B ` wset A B)"

definition wenc :: "(V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V" where
  "wenc B t = vpair (code B t) 0"

theorem W_copy:
  assumes "A \<in> elts (U n)" "\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)"
  shows "small (wset A B)" "wcopy A B \<in> elts (U n)"
    "bij_betw (wenc B) (wset A B) (elts (wcopy A B))"
proof -
  have h: "code B ` wset A B \<subseteq> elts (Mseq A B)" using code_mem by blast
  note c = copy_U[OF Mseq_U[OF assms] code_inj h]
  show "small (wset A B)" by (rule small_wset)
  show "wcopy A B \<in> elts (U n)" using c(1) by (simp add: wcopy_def)
  show "bij_betw (wenc B) (wset A B) (elts (wcopy A B))"
    using c(2) by (simp add: wcopy_def wenc_def[abs_def])
qed

end

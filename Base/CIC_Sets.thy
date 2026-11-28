theory CIC_Sets
  imports "ZFC_in_HOL.ZFC_Cardinals"
begin

text \<open>
  The set-theoretic ingredients of a model of the type theory, in the universe \<open>V\<close> of
  \<open>ZFC_in_HOL\<close>: functions, dependent function spaces, and universes.
\<close>

section \<open>Functions in Aczel's encoding\<close>

text \<open>
  A function is the set of pairs \<open>\<langle>a, y\<rangle>\<close> with \<open>y\<close> an element of the value at \<open>a\<close>. Its point is
  that a function whose values are all empty is itself empty, so that a function into proofs is
  a proof again when every proof is the empty set.
\<close>

definition alam :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V" where
  "alam A f \<equiv> set {vpair a y | a y. a \<in> elts A \<and> y \<in> elts (f a)}"

definition aapp :: "V \<Rightarrow> V \<Rightarrow> V" where
  "aapp g a \<equiv> set {y. vpair a y \<in> elts g}"

definition aPi :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V" where
  "aPi A B \<equiv> set {alam A f | f. \<forall>a \<in> elts A. f a \<in> elts (B a)}"

lemma small_alam: "small {vpair a y | a y. a \<in> elts A \<and> y \<in> elts (f a)}"
proof -
  have "{vpair a y | a y. a \<in> elts A \<and> y \<in> elts (f a)} \<subseteq> elts (VSigma A f)"
    by auto
  then show ?thesis by (rule down)
qed

lemma elts_alam: "elts (alam A f) = {vpair a y | a y. a \<in> elts A \<and> y \<in> elts (f a)}"
  by (simp add: alam_def small_alam)

lemma small_aapp: "small {y. vpair a y \<in> elts g}"
proof -
  have "inj_on (vpair a) {y. vpair a y \<in> elts g}"
    by (auto simp: inj_on_def)
  moreover have "vpair a ` {y. vpair a y \<in> elts g} \<subseteq> elts g"
    by auto
  then have "small (vpair a ` {y. vpair a y \<in> elts g})"
    by (rule down)
  ultimately show ?thesis
    by simp
qed

lemma elts_aapp: "elts (aapp g a) = {y. vpair a y \<in> elts g}"
  by (simp add: aapp_def small_aapp)

lemma alam_le_VSigma: "alam A f \<le> VSigma A f"
  by (auto simp: less_eq_V_def elts_alam)

lemma small_aPi: "small {alam A f | f. \<forall>a \<in> elts A. f a \<in> elts (B a)}"
proof -
  have "alam A f \<in> elts (VPow (VSigma A (\<lambda>a. \<Squnion>(elts (B a)))))"
    if f: "\<forall>a \<in> elts A. f a \<in> elts (B a)" for f
  proof -
    have "alam A f \<le> VSigma A (\<lambda>a. \<Squnion>(elts (B a)))"
      using f by (fastforce simp: less_eq_V_def elts_alam)
    then show ?thesis by simp
  qed
  then have "{alam A f | f. \<forall>a \<in> elts A. f a \<in> elts (B a)}
      \<subseteq> elts (VPow (VSigma A (\<lambda>a. \<Squnion>(elts (B a)))))"
    by blast
  then show ?thesis by (rule down)
qed

lemma elts_aPi: "elts (aPi A B) = {alam A f | f. \<forall>a \<in> elts A. f a \<in> elts (B a)}"
  by (simp add: aPi_def small_aPi)

lemma aapp_alam [simp]: "a \<in> elts A \<Longrightarrow> aapp (alam A f) a = f a"
  by (rule V_equalityI) (auto simp: elts_aapp elts_alam)

lemma alam_cong: "(\<And>a. a \<in> elts A \<Longrightarrow> f a = g a) \<Longrightarrow> alam A f = alam A g"
  by (rule V_equalityI) (auto simp: elts_alam)

lemma alam_aapp: "g \<in> elts (aPi A B) \<Longrightarrow> alam A (aapp g) = g"
  by (auto simp: elts_aPi intro!: alam_cong)

lemma aPi_I: "(\<And>a. a \<in> elts A \<Longrightarrow> f a \<in> elts (B a)) \<Longrightarrow> alam A f \<in> elts (aPi A B)"
  by (auto simp: elts_aPi)

lemma aPi_D: "g \<in> elts (aPi A B) \<Longrightarrow> a \<in> elts A \<Longrightarrow> aapp g a \<in> elts (B a)"
  by (auto simp: elts_aPi)

lemma aPi_cong: "(\<And>a. a \<in> elts A \<Longrightarrow> B a = B' a) \<Longrightarrow> aPi A B = aPi A B'"
  by (rule V_equalityI) (auto simp: elts_aPi)

lemma alam_eqI:
  assumes "g \<in> elts (aPi A B)" "h \<in> elts (aPi A B)"
    and "\<And>a. a \<in> elts A \<Longrightarrow> aapp g a = aapp h a"
  shows "g = h"
  by (metis alam_aapp alam_cong assms)

section \<open>Propositions\<close>

text \<open>A proposition is \<open>0\<close> (false, no proofs) or \<open>1\<close> (true, with the one proof \<open>0\<close>).\<close>

definition Props :: V where
  "Props \<equiv> set {0, 1}"

lemma elts_Props [simp]: "elts Props = {0, 1}"
  by (simp add: Props_def)

lemma alam_zero [simp]: "alam A (\<lambda>a. 0) = 0"
  by (rule V_equalityI) (auto simp: elts_alam)

lemma alam_eq_zero: "(\<And>a. a \<in> elts A \<Longrightarrow> f a = 0) \<Longrightarrow> alam A f = 0"
  by (rule V_equalityI) (auto simp: elts_alam)

text \<open>A function space into propositions is a proposition: true iff all of them are.\<close>
lemma aPi_Props:
  assumes "\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts Props"
  shows "aPi A B = (if \<forall>a \<in> elts A. B a = 1 then 1 else 0)"
proof (cases "\<forall>a \<in> elts A. B a = 1")
  case True
  have "elts (aPi A B) = {0}"
  proof -
    have "alam A f = 0" if "\<forall>a \<in> elts A. f a \<in> elts (B a)" for f
      using that True by (intro alam_eq_zero) auto
    moreover have "\<forall>a \<in> elts A. (0::V) \<in> elts (B a)"
      using True by simp
    ultimately show ?thesis
      unfolding elts_aPi by (smt (verit) Collect_cong alam_zero singleton_conv)
  qed
  then have "aPi A B = 1"
    by (metis elts_1 V_equalityI)
  with True show ?thesis by simp
next
  case False
  then obtain a where a: "a \<in> elts A" "B a = 0"
    using assms by fastforce
  have "elts (aPi A B) = {}"
    using a by (auto simp: elts_aPi intro!: bexI[of _ a])
  then have "aPi A B = 0"
    by (metis elts_0 V_equalityI empty_iff)
  with False show ?thesis by simp
qed

lemma aPi_Props_mem: "(\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts Props) \<Longrightarrow> aPi A B \<in> elts Props"
  by (simp add: aPi_Props)

section \<open>Universes\<close>

text \<open>
  A sequence of sets, each closed under dependent function spaces, containing the natural
  numbers, transitive, and an element of the next.

  Their existence is an AXIOM here. It does not follow from the axioms of \<open>ZFC_in_HOL\<close>:
  closure under dependent function spaces makes each of them the universe of sets below an
  inaccessible cardinal. This is the strength that Lean's type theory has.
\<close>
axiomatization U :: "nat \<Rightarrow> V" where
  U_trans: "Transset (U n)" and
  U_step: "U n \<in> elts (U (Suc n))" and
  U_omega: "\<omega> \<in> elts (U 0)" and
  U_Pi: "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow>
         aPi A B \<in> elts (U n)"

text \<open>The interpretation of \<open>Sort n\<close>.\<close>
definition sortV :: "nat \<Rightarrow> V" where
  "sortV n \<equiv> (case n of 0 \<Rightarrow> Props | Suc m \<Rightarrow> U m)"

lemma U_le_Suc: "U n \<le> U (Suc n)"
  using U_step U_trans by (auto simp: Transset_def)

lemma U_mono: "m \<le> n \<Longrightarrow> U m \<le> U n"
  by (rule lift_Suc_mono_le[of U, OF U_le_Suc])

lemma U_mem_mono: "m \<le> n \<Longrightarrow> x \<in> elts (U m) \<Longrightarrow> x \<in> elts (U n)"
  using U_mono by (auto simp: less_eq_V_def)

lemma U_elem: "x \<in> elts y \<Longrightarrow> y \<in> elts (U n) \<Longrightarrow> x \<in> elts (U n)"
  using U_trans by (auto simp: Transset_def less_eq_V_def)

lemma Props_in_U: "Props \<in> elts (U n)"
proof -
  have "Props \<in> elts \<omega>"
  proof -
    have "Props = ord_of_nat 2"
      by (rule V_equalityI) (auto simp: numeral_2_eq_2 succ_def one_V_def)
    then show ?thesis by (simp add: \<omega>_def)
  qed
  then have "Props \<in> elts (U 0)"
    using U_omega by (rule U_elem)
  then show ?thesis by (rule U_mem_mono[rotated]) simp
qed

lemma sortV_in_Suc: "sortV n \<in> elts (sortV (Suc n))"
  by (cases n) (simp_all add: sortV_def Props_in_U U_step)

text \<open>
  Function spaces stay in the sort that the typing rule assigns: \<open>imax m n\<close>, which is \<open>0\<close> if
  \<open>n\<close> is and the maximum otherwise.
\<close>
lemma sortV_Pi:
  assumes A: "A \<in> elts (sortV m)" and B: "\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (sortV n)"
  shows "aPi A B \<in> elts (sortV (if n = 0 then 0 else max m n))"
proof (cases n)
  case 0
  have "aPi A B \<in> elts Props"
    by (rule aPi_Props_mem) (use B 0 in \<open>simp add: sortV_def\<close>)
  with 0 show ?thesis by (simp add: sortV_def)
next
  case (Suc n')
  let ?k = "max (m - 1) n'"
  have "A \<in> elts (U ?k)"
  proof (cases m)
    case 0
    with A have "A \<in> elts Props" by (simp add: sortV_def)
    then show ?thesis using Props_in_U U_elem by blast
  next
    case (Suc m')
    with A show ?thesis by (auto simp: sortV_def intro: U_mem_mono[rotated])
  qed
  moreover have "B a \<in> elts (U ?k)" if "a \<in> elts A" for a
    using B[OF that] Suc by (auto simp: sortV_def intro: U_mem_mono[rotated])
  ultimately have "aPi A B \<in> elts (U ?k)" by (rule U_Pi)
  moreover have "max m n = Suc ?k"
    using Suc by (cases m) auto
  ultimately show ?thesis using Suc by (simp add: sortV_def)
qed

section \<open>Dependent pairs\<close>

text \<open>
  Structures are interpreted by dependent pairs. The universes are closed under them: a second
  AXIOM, which holds of the universes that the first one describes.
\<close>
axiomatization where
  U_Sigma: "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow>
            VSigma A B \<in> elts (U n)"

lemma sortV_mono: "m \<le> n \<Longrightarrow> 0 < n \<Longrightarrow> x \<in> elts (sortV m) \<Longrightarrow> x \<in> elts (sortV n)"
proof -
  assume mn: "m \<le> n" and n: "0 < n" and x: "x \<in> elts (sortV m)"
  from n obtain n' where n': "n = Suc n'" by (cases n) auto
  show ?thesis
  proof (cases m)
    case 0
    with x have "x \<in> elts Props" by (simp add: sortV_def)
    then have "x \<in> elts (U n')" using Props_in_U U_elem by blast
    with n' show ?thesis by (simp add: sortV_def)
  next
    case (Suc m')
    with x mn n' show ?thesis by (auto simp: sortV_def intro: U_mem_mono[rotated])
  qed
qed

lemma sortV_one: "0 < n \<Longrightarrow> 1 \<in> elts (sortV n)"
proof -
  assume "0 < n"
  moreover have "1 \<in> elts (sortV 0)" by (simp add: sortV_def Props_def)
  ultimately show ?thesis using sortV_mono[of 0 n 1] by simp
qed

lemma sortV_one': "1 \<in> elts (sortV n)"
proof (cases "n = 0")
  case True
  then show ?thesis by (simp add: sortV_def Props_def)
next
  case False
  then show ?thesis by (simp add: sortV_one)
qed

lemma sortV_Sigma:
  assumes "0 < n" "A \<in> elts (sortV n)" "\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (sortV n)"
  shows "VSigma A B \<in> elts (sortV n)"
  using assms by (cases n) (simp_all add: sortV_def U_Sigma)

lemma aapp_alam_out: "a \<notin> elts A \<Longrightarrow> aapp (alam A f) a = 0"
  by (rule V_equalityI) (auto simp: elts_aapp elts_alam)

end

theory W_Independence
  imports W_Universes.W_From_Universes
begin

text \<open>
  \<open>U_W\<close> does not follow from the other axioms about universes. Given any family \<open>K\<close> of
  universes that satisfies them and is moreover closed under subsets (as the intended ones,
  \<open>V\<^sub>\<kappa>\<close> for inaccessible \<open>\<kappa>\<close>, are), we build a family \<open>M\<close> that satisfies \<open>U_trans\<close>,
  \<open>U_step\<close>, \<open>U_omega\<close>, \<open>U_Pi\<close> and \<open>U_Sigma\<close>, but not \<open>U_W\<close>: the W-type of the natural numbers
  is not an element of \<open>M 0\<close>.

  \<open>M n\<close> keeps the elements of \<open>K n\<close> that are hereditarily of a few shapes: ordinals, sets with
  at most two elements, sets of pairs whose fibres are again of these shapes, full dependent
  function spaces of such sets, and the lower levels \<open>M m\<close>.
\<close>

section \<open>The shapes\<close>

inductive Good :: "V set \<Rightarrow> V \<Rightarrow> bool" for E where
  g_ord: "Ord x \<Longrightarrow> Good E x"
| g_base: "x \<in> E \<Longrightarrow> \<forall>y \<in> elts x. Good E y \<Longrightarrow> Good E x"
| g_pair: "Good E a \<Longrightarrow> Good E b \<Longrightarrow> Good E (set {a, b})"
| g_sig: "\<forall>y \<in> elts x. Good E y \<Longrightarrow> \<forall>y \<in> elts x. \<exists>a b. y = vpair a b \<Longrightarrow>
          \<forall>a. Good E (aapp x a) \<Longrightarrow> Good E x"
| g_pi: "\<forall>y \<in> elts x. Good E y \<Longrightarrow> x = aPi D C \<Longrightarrow> \<forall>d \<in> elts D. Good E (C d) \<Longrightarrow> Good E x"

lemma Good_elem:
  assumes "Good E x" "y \<in> elts x"
  shows "Good E y"
  using assms(1)
proof cases
  case g_ord then show ?thesis using assms(2) by (blast intro: Good.g_ord Ord_in_Ord)
next
  case g_base then show ?thesis using assms(2) by blast
next
  case (g_pair a b)
  then have "y = a \<or> y = b" using assms(2) by simp
  then show ?thesis using g_pair by blast
next
  case g_sig then show ?thesis using assms(2) by blast
next
  case g_pi then show ?thesis using assms(2) by blast
qed

lemma Good_mono:
  assumes "Good E x" "E \<subseteq> E'"
  shows "Good E' x"
  using assms(1)
proof (induction rule: Good.induct)
  case (g_ord x) then show ?case by (rule Good.g_ord)
next
  case (g_base x) then show ?case using assms(2) by (intro Good.g_base) blast+
next
  case (g_pair a b) show ?case by (rule Good.g_pair[OF g_pair.IH])
next
  case (g_sig x) then show ?case by (intro Good.g_sig) blast+
next
  case (g_pi x D C) then show ?case by (intro Good.g_pi[where x=x and D=D and C=C]) blast+
qed

lemma Good_vpair: "Good E a \<Longrightarrow> Good E b \<Longrightarrow> Good E (vpair a b)"
  unfolding vpair_def' by (intro g_pair)

lemma aapp_out: "(\<And>y. vpair a y \<notin> elts x) \<Longrightarrow> aapp x a = 0"
  by (rule V_equalityI) (simp add: elts_aapp)

lemma Good_alam:
  assumes D: "Good E D" and f: "\<And>d. d \<in> elts D \<Longrightarrow> Good E (f d)"
  shows "Good E (alam D f)"
proof (rule g_sig)
  show "\<forall>y \<in> elts (alam D f). Good E y"
  proof
    fix y assume "y \<in> elts (alam D f)"
    then obtain d c where y: "y = vpair d c" and d: "d \<in> elts D" and c: "c \<in> elts (f d)"
      by (auto simp: elts_alam)
    show "Good E y" unfolding y by (rule Good_vpair[OF Good_elem[OF D d] Good_elem[OF f[OF d] c]])
  qed
  show "\<forall>y \<in> elts (alam D f). \<exists>a b. y = vpair a b"
    by (auto simp: elts_alam)
  show "\<forall>a. Good E (aapp (alam D f) a)"
  proof
    fix a show "Good E (aapp (alam D f) a)"
    proof (cases "a \<in> elts D")
      case True then show ?thesis using f by simp
    next
      case False
      then have "aapp (alam D f) a = 0" by (intro aapp_out) (auto simp: elts_alam)
      then show ?thesis by (simp add: g_ord)
    qed
  qed
qed

lemma aapp_VSigma: "aapp (VSigma D C) a = (if a \<in> elts D then C a else 0)"
  by (rule V_equalityI) (auto simp: elts_aapp)

lemma Good_VSigma:
  assumes D: "Good E D" and C: "\<And>d. d \<in> elts D \<Longrightarrow> Good E (C d)"
  shows "Good E (VSigma D C)"
proof (rule g_sig)
  show "\<forall>y \<in> elts (VSigma D C). Good E y"
  proof
    fix y assume "y \<in> elts (VSigma D C)"
    then obtain d c where y: "y = vpair d c" and d: "d \<in> elts D" and c: "c \<in> elts (C d)" by blast
    show "Good E y" unfolding y by (rule Good_vpair[OF Good_elem[OF D d] Good_elem[OF C[OF d] c]])
  qed
  show "\<forall>y \<in> elts (VSigma D C). \<exists>a b. y = vpair a b" by auto
  show "\<forall>a. Good E (aapp (VSigma D C) a)"
    using C by (simp add: aapp_VSigma g_ord)
qed

lemma Good_aPi:
  assumes D: "Good E D" and C: "\<And>d. d \<in> elts D \<Longrightarrow> Good E (C d)"
  shows "Good E (aPi D C)"
proof (rule g_pi[OF _ refl])
  show "\<forall>y \<in> elts (aPi D C). Good E y"
  proof
    fix y assume "y \<in> elts (aPi D C)"
    then obtain f where y: "y = alam D f" and f: "\<forall>d \<in> elts D. f d \<in> elts (C d)"
      by (auto simp: elts_aPi)
    show "Good E y" unfolding y by (rule Good_alam[OF D]) (use Good_elem C f in blast)
  qed
  show "\<forall>d \<in> elts D. Good E (C d)" using C by blast
qed

section \<open>The family \<open>M\<close>\<close>

locale sep_universes =
  fixes K :: "nat \<Rightarrow> V"
  assumes K_trans: "Transset (K n)"
    and K_step: "K n \<in> elts (K (Suc n))"
    and K_omega: "\<omega> \<in> elts (K 0)"
    and K_Pi: "A \<in> elts (K n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (K n)) \<Longrightarrow> aPi A B \<in> elts (K n)"
    and K_Sigma: "A \<in> elts (K n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (K n)) \<Longrightarrow>
                  VSigma A B \<in> elts (K n)"
    and K_sep: "x \<in> elts (K n) \<Longrightarrow> y \<le> x \<Longrightarrow> y \<in> elts (K n)"
begin

primrec Es :: "nat \<Rightarrow> V set" where
  "Es 0 = {}"
| "Es (Suc n) = insert (set {x \<in> elts (K n). Good (Es n) x}) (Es n)"

definition M :: "nat \<Rightarrow> V" where
  "M n = set {x \<in> elts (K n). Good (Es n) x}"

lemma elts_M: "elts (M n) = {x \<in> elts (K n). Good (Es n) x}"
proof -
  have "small {x \<in> elts (K n). Good (Es n) x}" by (rule down[of _ "K n"]) blast
  then show ?thesis unfolding M_def by simp
qed

lemma K_elem: "x \<in> elts y \<Longrightarrow> y \<in> elts (K n) \<Longrightarrow> x \<in> elts (K n)"
  using K_trans by (auto simp: Transset_def less_eq_V_def)

lemma M_trans: "Transset (M n)"
  unfolding Transset_def less_eq_V_def
proof (intro ballI subsetI)
  fix y z assume "y \<in> elts (M n)" "z \<in> elts y"
  then show "z \<in> elts (M n)" by (auto simp: elts_M dest: K_elem Good_elem)
qed

lemma M_step: "M n \<in> elts (M (Suc n))"
proof -
  have "M n \<le> K n" by (auto simp: less_eq_V_def elts_M)
  then have "M n \<in> elts (K (Suc n))" by (rule K_sep[OF K_step])
  moreover have "Good (Es (Suc n)) (M n)"
  proof (rule g_base)
    show "M n \<in> Es (Suc n)" by (simp add: M_def)
    show "\<forall>y \<in> elts (M n). Good (Es (Suc n)) y"
      using Good_mono[of "Es n" _ "Es (Suc n)"] by (auto simp: elts_M)
  qed
  ultimately show ?thesis by (simp add: elts_M)
qed

lemma M_omega: "\<omega> \<in> elts (M 0)"
  by (simp add: elts_M K_omega g_ord)

lemma M_Pi:
  "A \<in> elts (M n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (M n)) \<Longrightarrow> aPi A B \<in> elts (M n)"
  by (auto simp: elts_M intro!: K_Pi Good_aPi)

lemma M_Sigma:
  "A \<in> elts (M n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (M n)) \<Longrightarrow> VSigma A B \<in> elts (M n)"
  by (auto simp: elts_M intro!: K_Sigma Good_VSigma)

end

section \<open>The natural numbers as a W-type are not of these shapes\<close>

definition Bn :: "V \<Rightarrow> V" where
  "Bn a = (if a = 0 then 0 else 1)"

abbreviation "Nw \<equiv> wset Props Bn"

definition sw :: "V \<Rightarrow> V" where
  "sw w = vpair 1 (alam 1 (\<lambda>_. w))"

lemma elts_one': "elts 1 = {0}" by simp

lemma alam1_inj: "alam 1 (\<lambda>_. w) = alam 1 (\<lambda>_. w') \<Longrightarrow> w = w'"
  by (metis aapp_alam elts_1 insertI1)

lemma z_in: "vpair 0 0 \<in> Nw"
proof (rule wI)
  have "alam (Bn 0) (aapp 0) = 0" by (rule alam_eq_zero) (simp add: Bn_def)
  then show "0 = alam (Bn 0) (aapp 0)" by simp
qed (auto simp: Bn_def)

lemma sw_in: "w \<in> Nw \<Longrightarrow> sw w \<in> Nw"
  unfolding sw_def
proof (rule wI)
  show "alam 1 (\<lambda>_. w) = alam (Bn 1) (aapp (alam 1 (\<lambda>_. w)))"
    by (simp add: Bn_def, rule alam_cong, simp)
qed (auto simp: Bn_def)

lemma fibre1: "vpair 1 y \<in> Nw \<longleftrightarrow> (\<exists>w \<in> Nw. y = alam 1 (\<lambda>_. w))"
proof
  assume "vpair 1 y \<in> Nw"
  then show "\<exists>w \<in> Nw. y = alam 1 (\<lambda>_. w)"
  proof cases
    case (wI a f)
    then have a: "a = 1" "f = y" by auto
    have "y = alam 1 (\<lambda>_. aapp y 0)"
      using wI(3) a by (simp add: Bn_def) (metis alam_cong elts_1 singletonD)
    moreover have "aapp y 0 \<in> Nw" using wI(4) a by (simp add: Bn_def)
    ultimately show ?thesis by blast
  qed
next
  assume "\<exists>w \<in> Nw. y = alam 1 (\<lambda>_. w)"
  then show "vpair 1 y \<in> Nw" using sw_in by (auto simp: sw_def)
qed

definition Gs :: "V set" where
  "Gs = (\<lambda>w. alam 1 (\<lambda>_. w)) ` Nw"

lemma small_Gs: "small Gs"
  unfolding Gs_def by (rule replacement[OF small_wset])

abbreviation "Nv \<equiv> set Nw"
abbreviation "Gv \<equiv> set Gs"

declare small_wset [simp] small_Gs [simp]

lemma elts_Nv: "elts Nv = Nw" by simp
lemma elts_Gv: "elts Gv = Gs" by simp

lemma fibre_Nv: "aapp Nv 1 = Gv"
proof (rule V_equalityI)
  fix y
  have "vpair 1 y \<in> elts Nv \<longleftrightarrow> y \<in> Gs"
    unfolding elts_Nv fibre1 Gs_def by blast
  then show "y \<in> elts (aapp Nv 1) \<longleftrightarrow> y \<in> elts Gv"
    unfolding elts_aapp elts_Gv by simp
qed

lemma single0_not_vpair: "set {0} \<noteq> vpair a b"
  using zero_notin_vpair by (metis elts_of_set insertI1 small_upair insert_absorb2)

lemma vpair_not_single: "c \<noteq> a \<Longrightarrow> vpair a c \<noteq> set {x}"
proof
  assume ne: "c \<noteq> a" and eq: "vpair a c = set {x}"
  have "elts (vpair a c) = {set {a, a}, set {a, c}}" by (simp add: vpair_def')
  moreover have "elts (set {x}) = {x}" by simp
  ultimately have "set {a, a} = set {a, c}" using eq by auto
  then have "{a} = {a, c}" by (metis elts_of_set small_upair insert_absorb2)
  with ne show False by auto
qed

lemma elts_alam_vpair: "y \<in> elts (alam D f) \<Longrightarrow> \<exists>a b. y = vpair a b"
  by (auto simp: elts_alam)

lemma elts_z: "elts (vpair 0 0) = {set {0}}"
  by (simp add: vpair_def')

lemma z_not_alam: "vpair 0 0 \<noteq> alam D f"
  using elts_alam_vpair[of "set {0}" D f] elts_z single0_not_vpair by auto

lemma alam1_z: "elts (alam 1 (\<lambda>_. vpair 0 0)) = {vpair 0 (set {0})}"
  by (auto simp: elts_alam elts_z)

lemma three_N: "vpair 0 0 \<in> Nw" "sw (vpair 0 0) \<in> Nw" "sw (sw (vpair 0 0)) \<in> Nw"
  "vpair 0 0 \<noteq> sw (vpair 0 0)" "sw (vpair 0 0) \<noteq> sw (sw (vpair 0 0))"
  "vpair 0 0 \<noteq> sw (sw (vpair 0 0))"
  using z_in sw_in by (auto simp: sw_def dest: alam1_inj)

lemma not_pair_set:
  assumes "x \<in> S" "y \<in> S" "z \<in> S" "x \<noteq> y" "y \<noteq> z" "x \<noteq> z" "small S"
  shows "set S \<noteq> set {a, b}"
proof
  assume "set S = set {a, b}"
  then have "S = {a, b}" using assms(7) by (metis elts_of_set small_upair)
  with assms show False by auto
qed

lemma Nv_not_pair: "Nv \<noteq> set {a, b}"
  by (rule not_pair_set[OF three_N small_wset])

lemma Gv_not_pair: "Gv \<noteq> set {a, b}"
proof (rule not_pair_set)
  show "alam 1 (\<lambda>_. vpair 0 0) \<in> Gs" "alam 1 (\<lambda>_. sw (vpair 0 0)) \<in> Gs"
    "alam 1 (\<lambda>_. sw (sw (vpair 0 0))) \<in> Gs"
    using three_N by (auto simp: Gs_def)
qed (use three_N small_Gs in \<open>auto dest: alam1_inj\<close>)

lemma Nv_not_Ord: "\<not> Ord Nv"
proof
  assume "Ord Nv"
  then have "set {0} \<in> Nw"
    using z_in elts_z Ord_trans[of "set {0}" "vpair 0 0" Nv] by (auto simp: elts_Nv)
  then show False by cases (use single0_not_vpair in auto)
qed

lemma Gv_not_Ord: "\<not> Ord Gv"
proof
  assume "Ord Gv"
  have "alam 1 (\<lambda>_. vpair 0 0) \<in> Gs" using z_in by (auto simp: Gs_def)
  with \<open>Ord Gv\<close> have "vpair 0 (set {0}) \<in> Gs"
    using alam1_z Ord_trans[of "vpair 0 (set {0})" "alam 1 (\<lambda>_. vpair 0 0)" Gv]
    by (auto simp: elts_Gv)
  then obtain w where "vpair 0 (set {0}) = alam 1 (\<lambda>_. w)" by (auto simp: Gs_def)
  moreover have "set {0} \<in> elts (vpair 0 (set {0}))" by (simp add: vpair_def')
  ultimately have "set {0} \<in> elts (alam 1 (\<lambda>_. w))" by simp
  then show False using elts_alam_vpair single0_not_vpair by metis
qed

lemma Nv_not_pi: "Nv \<noteq> aPi D C"
proof
  assume "Nv = aPi D C"
  moreover have "vpair 0 0 \<in> elts Nv" using z_in by simp
  ultimately have "vpair 0 0 \<in> elts (aPi D C)" by simp
  then show False by (auto simp: elts_aPi z_not_alam)
qed

lemma Gv_not_sig: "\<not> (\<forall>y \<in> elts Gv. \<exists>a b. y = vpair a b)"
proof
  assume "\<forall>y \<in> elts Gv. \<exists>a b. y = vpair a b"
  moreover have "alam 1 (\<lambda>_. vpair 0 0) \<in> elts Gv" using z_in by (auto simp: elts_Gv Gs_def)
  ultimately obtain a b where ab: "alam 1 (\<lambda>_. vpair 0 0) = vpair a b" by blast
  have "set {a, a} \<in> elts (vpair a b)" by (simp add: vpair_def')
  then have "set {a} = vpair 0 (set {0})" using ab alam1_z by simp
  moreover have "set {0} \<noteq> (0::V)" using single0_not_vpair
    by (metis elts_0 elts_of_set empty_iff insertI1 small_upair insert_absorb2)
  ultimately show False using vpair_not_single by metis
qed

lemma Gv_pi_C0:
  assumes eq: "Gv = aPi D C"
  shows "0 \<in> elts D" "C 0 = Nv"
proof -
  have z1: "alam 1 (\<lambda>_. vpair 0 0) \<in> elts (aPi D C)"
    using eq[symmetric] z_in by (auto simp: Gs_def)
  then obtain f where f: "alam 1 (\<lambda>_. vpair 0 0) = alam D f" "\<forall>d \<in> elts D. f d \<in> elts (C d)"
    by (auto simp: elts_aPi)
  have "vpair 0 (set {0}) \<in> elts (alam D f)" using f(1) alam1_z by (metis insertI1)
  then show D0: "0 \<in> elts D" by (auto simp: elts_alam)
  show "C 0 = Nv"
  proof (rule V_equalityI)
    fix c
    show "c \<in> elts (C 0) \<longleftrightarrow> c \<in> elts Nv"
    proof
      assume c: "c \<in> elts (C 0)"
      let ?g = "f(0 := c)"
      have "alam D ?g \<in> elts (aPi D C)"
        using f(2) c by (intro aPi_I) auto
      then obtain w where w: "w \<in> Nw" "alam D ?g = alam 1 (\<lambda>_. w)"
        using eq[symmetric] by (auto simp: Gs_def)
      from arg_cong[OF w(2), of "\<lambda>h. aapp h 0"] D0 have "c = w" by simp
      with w show "c \<in> elts Nv" by (simp add: elts_Nv)
    next
      assume "c \<in> elts Nv"
      then have "alam 1 (\<lambda>_. c) \<in> elts (aPi D C)"
        using eq[symmetric] by (auto simp: Gs_def)
      then obtain g where g: "alam 1 (\<lambda>_. c) = alam D g" "\<forall>d \<in> elts D. g d \<in> elts (C d)"
        by (auto simp: elts_aPi)
      from arg_cong[OF g(1), of "\<lambda>h. aapp h 0"] D0 have "c = g 0" by simp
      with g(2) D0 show "c \<in> elts (C 0)" by simp
    qed
  qed
qed

lemma not_Good: "Good {} x \<Longrightarrow> x \<noteq> Nv \<and> x \<noteq> Gv"
proof (induction rule: Good.induct)
  case (g_ord x)
  then show ?case using Nv_not_Ord Gv_not_Ord by auto
next
  case (g_base x)
  then show ?case by simp
next
  case (g_pair a b)
  then show ?case using Nv_not_pair Gv_not_pair by metis
next
  case (g_sig x)
  then show ?case using Gv_not_sig fibre_Nv by metis
next
  case (g_pi x D C)
  show ?case
  proof
    show "x \<noteq> Nv" using g_pi.hyps Nv_not_pi by metis
    show "x \<noteq> Gv"
    proof
      assume "x = Gv"
      with g_pi.hyps have "Gv = aPi D C" by simp
      from Gv_pi_C0[OF this] g_pi.IH show False by auto
    qed
  qed
qed

section \<open>The independence\<close>

context sep_universes
begin

lemma Props_M0: "Props \<in> elts (M 0)" and Bn_M0: "a \<in> elts Props \<Longrightarrow> Bn a \<in> elts (M 0)"
proof -
  have P: "Props = ord_of_nat 2"
    by (rule V_equalityI) (auto simp: numeral_2_eq_2 succ_def one_V_def)
  then have "Props \<in> elts (K 0)"
    using K_elem[OF _ K_omega, of Props] ord_of_nat_\<omega>[of 2] by metis
  moreover have "0 \<in> elts (K 0)" "1 \<in> elts (K 0)"
    using K_elem[of 0 Props 0] K_elem[of 1 Props 0] \<open>Props \<in> elts (K 0)\<close> by simp_all
  moreover have "Good (Es 0) Props" by (rule g_ord) (simp add: P)
  moreover have "Good (Es 0) 0" "Good (Es 0) 1" by (simp_all add: g_ord)
  ultimately show "Props \<in> elts (M 0)" "a \<in> elts Props \<Longrightarrow> Bn a \<in> elts (M 0)"
    by (simp_all add: elts_M Bn_def)
qed

text \<open>
  \<open>M\<close> satisfies the five axioms, and \<open>U_W\<close> fails for it at the W-type of the natural numbers
  (labels \<open>{0, 1}\<close>, no child at \<open>0\<close>, one child at \<open>1\<close>).
\<close>
theorem M_counter:
  "(\<forall>n. Transset (M n)) \<and> (\<forall>n. M n \<in> elts (M (Suc n))) \<and> \<omega> \<in> elts (M 0) \<and>
   (\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> aPi A B \<in> elts (M n)) \<and>
   (\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> VSigma A B \<in> elts (M n)) \<and>
   Props \<in> elts (M 0) \<and> (\<forall>a \<in> elts Props. Bn a \<in> elts (M 0)) \<and>
   \<not> (small (wset Props Bn) \<and> set (wset Props Bn) \<in> elts (M 0))"
proof (intro conjI)
  show "\<forall>n. Transset (M n)" using M_trans by blast
  show "\<forall>n. M n \<in> elts (M (Suc n))" using M_step by blast
  show "\<omega> \<in> elts (M 0)" by (rule M_omega)
  show "\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> aPi A B \<in> elts (M n)"
    using M_Pi by blast
  show "\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> VSigma A B \<in> elts (M n)"
    using M_Sigma by blast
  show "Props \<in> elts (M 0)" by (rule Props_M0)
  show "\<forall>a \<in> elts Props. Bn a \<in> elts (M 0)" using Bn_M0 by blast
  show "\<not> (small (wset Props Bn) \<and> set (wset Props Bn) \<in> elts (M 0))"
  proof
    assume "small (wset Props Bn) \<and> set (wset Props Bn) \<in> elts (M 0)"
    then have "Good {} Nv" by (simp add: elts_M)
    then show False using not_Good by blast
  qed
qed

end

text \<open>
  So a proof of \<open>U_W\<close> from the other axioms, which would hold of every family satisfying them,
  would refute the existence of any family \<open>K\<close> as in \<open>sep_universes\<close>.
\<close>
theorem U_W_not_derivable:
  assumes "sep_universes K"
  shows "\<exists>M :: nat \<Rightarrow> V.
   (\<forall>n. Transset (M n)) \<and> (\<forall>n. M n \<in> elts (M (Suc n))) \<and> \<omega> \<in> elts (M 0) \<and>
   (\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> aPi A B \<in> elts (M n)) \<and>
   (\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> VSigma A B \<in> elts (M n)) \<and>
   \<not> (\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow>
        small (wset A B) \<and> set (wset A B) \<in> elts (M n))"
proof -
  interpret sep_universes K by (rule assms)
  note c = M_counter
  show ?thesis
  proof (intro exI[of _ M] conjI)
    show "\<forall>n. Transset (M n)" "\<forall>n. M n \<in> elts (M (Suc n))" "\<omega> \<in> elts (M 0)"
      "\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> aPi A B \<in> elts (M n)"
      "\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow> VSigma A B \<in> elts (M n)"
      using c by simp_all
    show "\<not> (\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow>
        small (wset A B) \<and> set (wset A B) \<in> elts (M n))"
    proof
      assume H: "\<forall>n A B. A \<in> elts (M n) \<longrightarrow> (\<forall>a \<in> elts A. B a \<in> elts (M n)) \<longrightarrow>
        small (wset A B) \<and> set (wset A B) \<in> elts (M n)"
      have "small (wset Props Bn) \<and> set (wset Props Bn) \<in> elts (M 0)"
        using H[rule_format, where n=0 and A=Props and B=Bn] Props_M0 Bn_M0 by blast
      with c show False by simp
    qed
  qed
qed

end

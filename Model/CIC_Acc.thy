theory CIC_Acc
  imports CIC_Model
begin

text \<open>
  Accessibility, for well-founded recursion: the values in the model of Lean's \<open>Acc\<close>, a
  proposition that eliminates into every sort, and of its recursor, with their types and the
  equation by which the recursor computes. \<open>Acc r x\<close> is true if \<open>x\<close> is in the accessible part of
  the relation; a proof of it is \<open>0\<close>, as every proof; the recursor is defined by recursion over
  the accessible part.
\<close>

section \<open>The accessible part\<close>

text \<open>\<open>r y x\<close>, for a relation of the model on the type \<open>A\<close>.\<close>
definition below :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> bool" where
  "below A R y x \<equiv> y \<in> elts A \<and> x \<in> elts A \<and> aapp (aapp R y) x = 1"

definition accP :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> bool" where
  "accP A R x \<equiv> x \<in> elts A \<and> Wellfounded.accp (below A R) x"

lemma accP_intro:
  "x \<in> elts A \<Longrightarrow> (\<And>y. below A R y x \<Longrightarrow> accP A R y) \<Longrightarrow> accP A R x"
  unfolding accP_def by (auto intro: accp.accI)

lemma accP_below: "accP A R x \<Longrightarrow> below A R y x \<Longrightarrow> accP A R y"
  unfolding accP_def by (auto intro: accp_downward simp: below_def)

lemma accP_induct [consumes 1, case_names step]:
  assumes "accP A R x"
    and "\<And>x. accP A R x \<Longrightarrow> (\<And>y. below A R y x \<Longrightarrow> P y) \<Longrightarrow> P x"
  shows "P x"
proof -
  from assms(1) have "Wellfounded.accp (below A R) x" "x \<in> elts A" by (simp_all add: accP_def)
  then show ?thesis
  proof (induction rule: accp.induct)
    case (accI x)
    show ?case
    proof (rule assms(2))
      show "accP A R x" using accI.prems accI.hyps by (auto simp: accP_def intro: accp.accI)
      fix y assume "below A R y x"
      with accI.IH[of y] show "P y" by (simp add: below_def)
    qed
  qed
qed

text \<open>The relation that the recursion follows.\<close>
definition accS :: "V \<Rightarrow> V \<Rightarrow> (V \<times> V) set" where
  "accS A R = {(y, x). below A R y x \<and> accP A R x}"

lemma wf_accS: "wf (accS A R)"
proof (rule wfUNIVI)
  fix P :: "V \<Rightarrow> bool" and x
  assume ih: "\<forall>x. (\<forall>y. (y, x) \<in> accS A R \<longrightarrow> P y) \<longrightarrow> P x"
  have acc: "P x" if "accP A R x" for x
    using that
  proof (induction rule: accP_induct)
    case (step x)
    from ih[rule_format, of x] step show ?case by (auto simp: accS_def)
  qed
  show "P x"
  proof (cases "accP A R x")
    case True
    then show ?thesis by (rule acc)
  next
    case False
    with ih[rule_format, of x] show ?thesis by (auto simp: accS_def)
  qed
qed

section \<open>\<open>Acc\<close> and \<open>Acc.intro\<close>\<close>

definition relT :: "V \<Rightarrow> V" where
  "relT A = aPi A (\<lambda>_. aPi A (\<lambda>_. Props))"

lemma relT_Props: "R \<in> elts (relT A) \<Longrightarrow> y \<in> elts A \<Longrightarrow> x \<in> elts A \<Longrightarrow> aapp (aapp R y) x \<in> elts Props"
proof -
  assume R: "R \<in> elts (relT A)" and y: "y \<in> elts A" and x: "x \<in> elts A"
  from aPi_D[OF aPi_D[OF R[unfolded relT_def] y] x] show ?thesis .
qed

definition accV :: "nat \<Rightarrow> V" where
  "accV u = alam (sortV u) (\<lambda>A. alam (relT A) (\<lambda>R. alam A (\<lambda>x. if accP A R x then 1 else 0)))"

definition accT :: "nat \<Rightarrow> V" where
  "accT u = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi A (\<lambda>_. Props)))"

lemma accV_mem: "accV u \<in> elts (accT u)"
  unfolding accV_def accT_def by (intro aPi_I) simp

lemma accV_app:
  "A \<in> elts (sortV u) \<Longrightarrow> R \<in> elts (relT A) \<Longrightarrow> x \<in> elts A \<Longrightarrow>
   aapp (aapp (aapp (accV u) A) R) x = (if accP A R x then 1 else 0)"
  by (simp add: accV_def)

text \<open>The type of proofs that all predecessors of \<open>x\<close> are accessible.\<close>
definition predsT :: "nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "predsT u A R x =
     aPi A (\<lambda>y. aPi (aapp (aapp R y) x) (\<lambda>_. aapp (aapp (aapp (accV u) A) R) y))"

lemma imp_Props: "P \<in> elts Props \<Longrightarrow> Q \<in> elts Props \<Longrightarrow> aPi P (\<lambda>_. Q) = (if P = 1 \<longrightarrow> Q = 1 then 1 else 0)"
  by (subst aPi_Props) auto

lemma predsT_eq:
  assumes "A \<in> elts (sortV u)" "R \<in> elts (relT A)" "x \<in> elts A"
  shows "predsT u A R x = (if \<forall>y. below A R y x \<longrightarrow> accP A R y then 1 else 0)"
proof -
  have "aPi (aapp (aapp R y) x) (\<lambda>_. aapp (aapp (aapp (accV u) A) R) y) =
      (if below A R y x \<longrightarrow> accP A R y then 1 else 0)" if "y \<in> elts A" for y
    using that assms relT_Props[OF assms(2) that assms(3)]
    by (subst imp_Props) (auto simp: accV_app below_def)
  then show ?thesis
    unfolding predsT_def
    by (subst aPi_Props) (auto simp: below_def)
qed

definition accintroT :: "nat \<Rightarrow> V" where
  "accintroT u = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi A (\<lambda>x.
     aPi (predsT u A R x) (\<lambda>_. aapp (aapp (aapp (accV u) A) R) x))))"

lemma accintro_holds: "accintroT u = 1"
proof -
  have "aPi (predsT u A R x) (\<lambda>_. aapp (aapp (aapp (accV u) A) R) x) = 1"
    if "A \<in> elts (sortV u)" "R \<in> elts (relT A)" "x \<in> elts A" for A R x
    using that by (subst imp_Props) (auto simp: predsT_eq accV_app intro: accP_intro)
  note inner = this
  have x: "aPi A (\<lambda>x. aPi (predsT u A R x) (\<lambda>_. aapp (aapp (aapp (accV u) A) R) x)) = 1"
    if "A \<in> elts (sortV u)" "R \<in> elts (relT A)" for A R
    by (subst aPi_Props) (simp_all add: inner[OF that])
  have r: "aPi (relT A) (\<lambda>R. aPi A (\<lambda>x.
      aPi (predsT u A R x) (\<lambda>_. aapp (aapp (aapp (accV u) A) R) x))) = 1"
    if "A \<in> elts (sortV u)" for A
    by (subst aPi_Props) (simp_all add: x[OF that])
  show ?thesis
    unfolding accintroT_def by (subst aPi_Props) (simp_all add: r)
qed

section \<open>The recursor\<close>

text \<open>One step: the minor premise at \<open>x\<close>, a proof, and the results for the predecessors.\<close>
definition accG :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V" where
  "accG A R i f x =
     aapp (aapp (aapp i x) 0) (alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>_. f y)))"

definition accF :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "accF A R i = wfrec (accS A R) (accG A R i)"

lemma accF_unfold:
  assumes R: "R \<in> elts (relT A)" and x: "accP A R x"
  shows "accF A R i x = accG A R i (accF A R i) x"
proof -
  from x have xA: "x \<in> elts A" by (simp add: accP_def)
  have "alam (aapp (aapp R y) x) (\<lambda>_. Wfrec.cut (accF A R i) (accS A R) x y) =
      alam (aapp (aapp R y) x) (\<lambda>_. accF A R i y)" if y: "y \<in> elts A" for y
  proof (cases "aapp (aapp R y) x = 1")
    case True
    with y xA x have "(y, x) \<in> accS A R" by (simp add: accS_def below_def)
    then show ?thesis by (simp add: Wfrec.cut_apply)
  next
    case False
    with relT_Props[OF R y xA] have "aapp (aapp R y) x = 0" by auto
    then show ?thesis by (intro alam_cong) simp
  qed
  note eq = this
  have "alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>_. Wfrec.cut (accF A R i) (accS A R) x y)) =
      alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>_. accF A R i y))"
    by (rule alam_cong) (rule eq)
  then have "accG A R i (Wfrec.cut (accF A R i) (accS A R) x) x = accG A R i (accF A R i) x"
    unfolding accG_def by simp
  with wfrec[OF wf_accS, of A R "accG A R i" x] show ?thesis by (simp add: accF_def)
qed

text \<open>The types of the motive and of the minor premise, at levels \<open>u\<close> (motive) and \<open>v\<close>.\<close>
definition accmoT :: "nat \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "accmoT u v A R = aPi A (\<lambda>a. aPi (aapp (aapp (aapp (accV v) A) R) a) (\<lambda>_. sortV u))"

definition accminT :: "nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "accminT v A R mo = aPi A (\<lambda>x. aPi (predsT v A R x) (\<lambda>h.
     aPi (aPi A (\<lambda>y. aPi (aapp (aapp R y) x) (\<lambda>a. aapp (aapp mo y) (aapp (aapp h y) a))))
       (\<lambda>_. aapp (aapp mo x) 0)))"

lemma accF_mem:
  assumes A: "A \<in> elts (sortV v)" and R: "R \<in> elts (relT A)"
    and i: "i \<in> elts (accminT v A R mo)" and x: "accP A R x"
  shows "accF A R i x \<in> elts (aapp (aapp mo x) 0)"
  using x
proof (induction rule: accP_induct)
  case (step x)
  from step.hyps have xA: "x \<in> elts A" by (simp add: accP_def)
  have h: "0 \<in> elts (predsT v A R x)"
    using step.hyps by (auto simp: predsT_eq[OF A R xA] intro: accP_below)
  have "alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>_. accF A R i y)) \<in>
      elts (aPi A (\<lambda>y. aPi (aapp (aapp R y) x) (\<lambda>a. aapp (aapp mo y) (aapp (aapp 0 y) a))))"
  proof (intro aPi_I)
    fix y a assume y: "y \<in> elts A" and a: "a \<in> elts (aapp (aapp R y) x)"
    from a relT_Props[OF R y xA] have "aapp (aapp R y) x = 1" by auto
    with y xA have "below A R y x" by (simp add: below_def)
    from step.IH[OF this] show "accF A R i y \<in> elts (aapp (aapp mo y) (aapp (aapp 0 y) a))" by simp
  qed
  from aPi_D[OF aPi_D[OF aPi_D[OF i[unfolded accminT_def] xA] h] this]
  show ?case by (simp add: accF_unfold[OF R step.hyps] accG_def)
qed

definition accrecT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "accrecT u v = aPi (sortV v) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi (accmoT u v A R) (\<lambda>mo.
     aPi (accminT v A R mo) (\<lambda>i. aPi A (\<lambda>a.
       aPi (aapp (aapp (aapp (accV v) A) R) a) (\<lambda>t. aapp (aapp mo a) t))))))"

definition accrecV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "accrecV u v = alam (sortV v) (\<lambda>A. alam (relT A) (\<lambda>R. alam (accmoT u v A R) (\<lambda>mo.
     alam (accminT v A R mo) (\<lambda>i. alam A (\<lambda>a.
       alam (aapp (aapp (aapp (accV v) A) R) a) (\<lambda>t. accF A R i a))))))"

lemma accrecV_mem: "accrecV u v \<in> elts (accrecT u v)"
  unfolding accrecV_def accrecT_def
proof (intro aPi_I)
  fix A R mo i a t
  assume A: "A \<in> elts (sortV v)" and R: "R \<in> elts (relT A)"
    and i: "i \<in> elts (accminT v A R mo)" and a: "a \<in> elts A"
    and t: "t \<in> elts (aapp (aapp (aapp (accV v) A) R) a)"
  from t A R a have acc: "accP A R a" and "t = 0"
    by (auto simp: accV_app split: if_splits)
  with accF_mem[OF A R i acc] show "accF A R i a \<in> elts (aapp (aapp mo a) t)" by simp
qed

lemma accrecV_app:
  assumes "A \<in> elts (sortV v)" "R \<in> elts (relT A)" "mo \<in> elts (accmoT u v A R)"
    "i \<in> elts (accminT v A R mo)" "a \<in> elts A" "t \<in> elts (aapp (aapp (aapp (accV v) A) R) a)"
  shows "aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) a) t = accF A R i a"
  using assms by (simp add: accrecV_def)

text \<open>
  How the recursor computes: at \<open>Acc.intro x h\<close> it is the minor premise at \<open>x\<close>, \<open>h\<close> and the
  recursor at the predecessors.
\<close>
lemma accrec_iota:
  assumes A: "A \<in> elts (sortV v)" and R: "R \<in> elts (relT A)" and mo: "mo \<in> elts (accmoT u v A R)"
    and i: "i \<in> elts (accminT v A R mo)" and x: "x \<in> elts A" and h: "h \<in> elts (predsT v A R x)"
  shows "accF A R i x =
    aapp (aapp (aapp i x) h) (alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>a.
      aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) y) (aapp (aapp h y) a))))"
proof -
  from h have all: "\<And>y. below A R y x \<Longrightarrow> accP A R y" and h0: "h = 0"
    by (auto simp: predsT_eq[OF A R x] split: if_splits)
  from x all have acc: "accP A R x" by (rule accP_intro)
  have "alam (aapp (aapp R y) x) (\<lambda>a.
        aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) y) (aapp (aapp h y) a)) =
      alam (aapp (aapp R y) x) (\<lambda>_. accF A R i y)" if y: "y \<in> elts A" for y
  proof (rule alam_cong)
    fix a assume a: "a \<in> elts (aapp (aapp R y) x)"
    with relT_Props[OF R y x] have "aapp (aapp R y) x = 1" by auto
    with y x have "accP A R y" by (intro all) (simp add: below_def)
    with A R y have "0 \<in> elts (aapp (aapp (aapp (accV v) A) R) y)" by (simp add: accV_app)
    from accrecV_app[OF A R mo i y this]
    show "aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) y) (aapp (aapp h y) a) =
      accF A R i y" by (simp add: h0)
  qed
  note eq = this
  have "alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>a.
        aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) y) (aapp (aapp h y) a))) =
      alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>_. accF A R i y))"
    by (rule alam_cong) (rule eq)
  then show ?thesis
    by (simp add: accF_unfold[OF R acc] accG_def h0)
qed

end

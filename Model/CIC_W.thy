theory CIC_W
  imports CIC_Model
begin

text \<open>
  W-types, for inductive types that branch over a type (Mathlib's \<open>WType\<close>): the values in the
  model of \<open>WType\<close>, \<open>WType.mk\<close> and \<open>WType.rec\<close>, with their types and the equation by which
  the recursor computes. \<open>WType \<beta>\<close> for \<open>\<beta> : \<alpha> \<rightarrow> Type\<close> is the set of well-founded trees
  whose nodes are labelled by \<open>a \<in> \<alpha>\<close> and have a child for every element of \<open>\<beta> a\<close>; a node is
  the pair of its label and the function from \<open>\<beta> a\<close> to its children.
\<close>

section \<open>The trees\<close>

inductive_set wset :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V set" for A B where
  wI: "a \<in> elts A \<Longrightarrow> f = alam (B a) (aapp f) \<Longrightarrow> (\<And>b. b \<in> elts (B a) \<Longrightarrow> aapp f b \<in> wset A B) \<Longrightarrow>
       vpair a f \<in> wset A B"

text \<open>
  The universes are closed under W-types: a third AXIOM about them (\<open>CIC_Sets\<close>), which holds of
  the universes below an inaccessible cardinal that the first one describes, as the closure
  under dependent pairs does.
\<close>
axiomatization where
  U_W: "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow>
        small (wset A B) \<and> set (wset A B) \<in> elts (U n)"

definition wtype :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V" where
  "wtype A B = set (wset A B)"

lemma wtype_U:
  "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow> wtype A B \<in> elts (U n)"
  using U_W by (simp add: wtype_def)

lemma elts_wtype:
  "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow> elts (wtype A B) = wset A B"
  using U_W by (simp add: wtype_def)

text \<open>The subtrees, along which the recursion goes.\<close>
definition wsub :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> (V \<times> V) set" where
  "wsub A B = {(aapp f b, vpair a f) | a f b. vpair a f \<in> wset A B \<and> b \<in> elts (B a)}"

lemma wf_wsub: "wf (wsub A B)"
proof (rule wfUNIVI)
  fix P :: "V \<Rightarrow> bool" and x
  assume ih: "\<forall>x. (\<forall>y. (y, x) \<in> wsub A B \<longrightarrow> P y) \<longrightarrow> P x"
  have tree: "P t" if "t \<in> wset A B" for t
    using that
  proof (induction rule: wset.induct)
    case (wI a f)
    show ?case
    proof (rule ih[rule_format])
      fix y assume "(y, vpair a f) \<in> wsub A B"
      then obtain b where "y = aapp f b" "b \<in> elts (B a)" by (auto simp: wsub_def)
      with wI.IH show "P y" by simp
    qed
  qed
  show "P x"
  proof (cases "x \<in> wset A B")
    case True
    then show ?thesis by (rule tree)
  next
    case False
    have "\<forall>y. (y, x) \<in> wsub A B \<longrightarrow> P y" using False by (auto simp: wsub_def)
    with ih show ?thesis by blast
  qed
qed

section \<open>\<open>WType\<close> and \<open>WType.mk\<close>\<close>

text \<open>At levels \<open>u\<close> (labels) and \<open>v\<close> (branchings): \<open>\<alpha> : Type u\<close>, \<open>\<beta> : \<alpha> \<rightarrow> Type v\<close>.\<close>
definition brT :: "nat \<Rightarrow> V \<Rightarrow> V" where
  "brT v A = aPi A (\<lambda>_. sortV (Suc v))"

lemma brT_U:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)" and a: "a \<in> elts A"
  shows "aapp Bv a \<in> elts (U (max u v))"
  using aPi_D[OF Bv[unfolded brT_def] a] by (auto simp: sortV_def intro: U_mem_mono[rotated])

lemma A_U: "A \<in> elts (sortV (Suc u)) \<Longrightarrow> A \<in> elts (U (max u v))"
  by (auto simp: sortV_def intro: U_mem_mono[rotated])

abbreviation "wt A Bv \<equiv> wtype A (aapp Bv)"

lemma wt_sort:
  "A \<in> elts (sortV (Suc u)) \<Longrightarrow> Bv \<in> elts (brT v A) \<Longrightarrow> wt A Bv \<in> elts (sortV (Suc (max u v)))"
  by (simp add: sortV_def wtype_U A_U brT_U)

lemma elts_wt:
  "A \<in> elts (sortV (Suc u)) \<Longrightarrow> Bv \<in> elts (brT v A) \<Longrightarrow> elts (wt A Bv) = wset A (aapp Bv)"
  by (rule elts_wtype[of _ "max u v"]) (simp_all add: A_U brT_U)

definition wV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wV u v = alam (sortV (Suc u)) (\<lambda>A. alam (brT v A) (\<lambda>Bv. wt A Bv))"

definition wT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wT u v = aPi (sortV (Suc u)) (\<lambda>A. aPi (brT v A) (\<lambda>_. sortV (Suc (max u v))))"

lemma wV_mem: "wV u v \<in> elts (wT u v)"
  unfolding wV_def wT_def by (intro aPi_I) (rule wt_sort)

lemma wV_app:
  "A \<in> elts (sortV (Suc u)) \<Longrightarrow> Bv \<in> elts (brT v A) \<Longrightarrow> aapp (aapp (wV u v) A) Bv = wt A Bv"
  by (simp add: wV_def)

text \<open>The children of a node with label \<open>a\<close>.\<close>
definition kidsT :: "nat \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "kidsT u v A Bv a = aPi (aapp Bv a) (\<lambda>_. aapp (aapp (wV u v) A) Bv)"

definition wmkV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wmkV u v = alam (sortV (Suc u)) (\<lambda>A. alam (brT v A) (\<lambda>Bv. alam A (\<lambda>a.
     alam (kidsT u v A Bv a) (\<lambda>f. vpair a f))))"

definition wmkT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wmkT u v = aPi (sortV (Suc u)) (\<lambda>A. aPi (brT v A) (\<lambda>Bv. aPi A (\<lambda>a.
     aPi (kidsT u v A Bv a) (\<lambda>_. aapp (aapp (wV u v) A) Bv))))"

lemma node_mem:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)" and a: "a \<in> elts A"
    and f: "f \<in> elts (kidsT u v A Bv a)"
  shows "vpair a f \<in> elts (wt A Bv)"
proof -
  have f': "f \<in> elts (aPi (aapp Bv a) (\<lambda>_. wt A Bv))"
    using f by (simp add: kidsT_def wV_app[OF A Bv])
  have "vpair a f \<in> wset A (aapp Bv)"
  proof (rule wI[OF a])
    show "f = alam (aapp Bv a) (aapp f)" by (rule alam_aapp[OF f', symmetric])
    fix b assume "b \<in> elts (aapp Bv a)"
    from aPi_D[OF f' this] show "aapp f b \<in> wset A (aapp Bv)" by (simp add: elts_wt[OF A Bv])
  qed
  then show ?thesis by (simp add: elts_wt[OF A Bv])
qed

lemma wmkV_mem: "wmkV u v \<in> elts (wmkT u v)"
  unfolding wmkV_def wmkT_def by (intro aPi_I) (simp add: wV_app node_mem)

lemma wmkV_app:
  "A \<in> elts (sortV (Suc u)) \<Longrightarrow> Bv \<in> elts (brT v A) \<Longrightarrow> a \<in> elts A \<Longrightarrow> f \<in> elts (kidsT u v A Bv a) \<Longrightarrow>
   aapp (aapp (aapp (aapp (wmkV u v) A) Bv) a) f = vpair a f"
  by (simp add: wmkV_def)

section \<open>The recursor\<close>

text \<open>One step: the minor premise at the label, the children and the results for them.\<close>
definition wG :: "V \<Rightarrow> V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V" where
  "wG Bv i F t = aapp (aapp (aapp i (vfst t)) (vsnd t))
     (alam (aapp Bv (vfst t)) (\<lambda>b. F (aapp (vsnd t) b)))"

definition wF :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "wF A Bv i = wfrec (wsub A (aapp Bv)) (wG Bv i)"

lemma wF_unfold:
  assumes t: "vpair a f \<in> wset A (aapp Bv)"
  shows "wF A Bv i (vpair a f) = aapp (aapp (aapp i a) f) (alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b)))"
proof -
  have "alam (aapp Bv a) (\<lambda>b. Wfrec.cut (wF A Bv i) (wsub A (aapp Bv)) (vpair a f) (aapp f b)) =
      alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b))"
  proof (rule alam_cong)
    fix b assume "b \<in> elts (aapp Bv a)"
    with t have "(aapp f b, vpair a f) \<in> wsub A (aapp Bv)" by (auto simp: wsub_def)
    then show "Wfrec.cut (wF A Bv i) (wsub A (aapp Bv)) (vpair a f) (aapp f b) = wF A Bv i (aapp f b)"
      by (simp add: Wfrec.cut_apply)
  qed
  then have "wG Bv i (Wfrec.cut (wF A Bv i) (wsub A (aapp Bv)) (vpair a f)) (vpair a f) =
      aapp (aapp (aapp i a) f) (alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b)))"
    by (simp add: wG_def)
  with wfrec[OF wf_wsub, of A "aapp Bv" "wG Bv i" "vpair a f"] show ?thesis
    by (simp add: wF_def)
qed

text \<open>The types of the motive and of the minor premise, at levels \<open>w\<close> (motive), \<open>u\<close> and \<open>v\<close>.\<close>
definition wmoT :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "wmoT w u v A Bv = aPi (aapp (aapp (wV u v) A) Bv) (\<lambda>_. sortV w)"

definition wminT :: "nat \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "wminT u v A Bv mo = aPi A (\<lambda>a. aPi (kidsT u v A Bv a) (\<lambda>f.
     aPi (aPi (aapp Bv a) (\<lambda>b. aapp mo (aapp f b)))
       (\<lambda>_. aapp mo (aapp (aapp (aapp (aapp (wmkV u v) A) Bv) a) f))))"

lemma wF_mem:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)"
    and i: "i \<in> elts (wminT u v A Bv mo)" and t: "t \<in> elts (wt A Bv)"
  shows "wF A Bv i t \<in> elts (aapp mo t)"
proof -
  from t have "t \<in> wset A (aapp Bv)" by (simp add: elts_wt[OF A Bv])
  then show ?thesis
  proof (induction rule: wset.induct)
    case (wI a f)
    have tw: "vpair a f \<in> wset A (aapp Bv)"
      using wI.hyps wI.IH by (blast intro: wset.wI)
    have fk: "f \<in> elts (kidsT u v A Bv a)"
    proof -
      have "alam (aapp Bv a) (aapp f) \<in> elts (aPi (aapp Bv a) (\<lambda>_. wt A Bv))"
        by (rule aPi_I) (simp add: elts_wt[OF A Bv] wI.hyps(3))
      then show ?thesis using wI.hyps(2) by (simp add: kidsT_def wV_app[OF A Bv])
    qed
    have rs: "alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b)) \<in> elts (aPi (aapp Bv a) (\<lambda>b. aapp mo (aapp f b)))"
      by (rule aPi_I) (rule wI.IH)
    from aPi_D[OF aPi_D[OF aPi_D[OF i[unfolded wminT_def] wI.hyps(1)] fk] rs]
    show ?case by (simp add: wF_unfold[OF tw] wmkV_app[OF A Bv wI.hyps(1) fk])
  qed
qed

definition wrecT :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> V" where
  "wrecT w u v = aPi (sortV (Suc u)) (\<lambda>A. aPi (brT v A) (\<lambda>Bv. aPi (wmoT w u v A Bv) (\<lambda>mo.
     aPi (wminT u v A Bv mo) (\<lambda>i. aPi (aapp (aapp (wV u v) A) Bv) (\<lambda>t. aapp mo t)))))"

definition wrecV :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> V" where
  "wrecV w u v = alam (sortV (Suc u)) (\<lambda>A. alam (brT v A) (\<lambda>Bv. alam (wmoT w u v A Bv) (\<lambda>mo.
     alam (wminT u v A Bv mo) (\<lambda>i. alam (aapp (aapp (wV u v) A) Bv) (\<lambda>t. wF A Bv i t)))))"

lemma wrecV_mem: "wrecV w u v \<in> elts (wrecT w u v)"
  unfolding wrecV_def wrecT_def
proof (intro aPi_I)
  fix A Bv mo i t
  assume A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)"
    and i: "i \<in> elts (wminT u v A Bv mo)" and t: "t \<in> elts (aapp (aapp (wV u v) A) Bv)"
  from t have "t \<in> elts (wt A Bv)" by (simp add: wV_app[OF A Bv])
  from wF_mem[OF A Bv i this] show "wF A Bv i t \<in> elts (aapp mo t)" .
qed

lemma wrecV_app:
  assumes "A \<in> elts (sortV (Suc u))" "Bv \<in> elts (brT v A)" "mo \<in> elts (wmoT w u v A Bv)"
    "i \<in> elts (wminT u v A Bv mo)" "t \<in> elts (aapp (aapp (wV u v) A) Bv)"
  shows "aapp (aapp (aapp (aapp (aapp (wrecV w u v) A) Bv) mo) i) t = wF A Bv i t"
  using assms by (simp add: wrecV_def)

text \<open>
  How the recursor computes: at \<open>WType.mk a f\<close> it is the minor premise at \<open>a\<close>, \<open>f\<close> and the
  recursor at the children.
\<close>
lemma wrec_iota:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)"
    and mo: "mo \<in> elts (wmoT w u v A Bv)" and i: "i \<in> elts (wminT u v A Bv mo)"
    and a: "a \<in> elts A" and f: "f \<in> elts (kidsT u v A Bv a)"
  shows "wF A Bv i (aapp (aapp (aapp (aapp (wmkV u v) A) Bv) a) f) =
    aapp (aapp (aapp i a) f) (alam (aapp Bv a) (\<lambda>b.
      aapp (aapp (aapp (aapp (aapp (wrecV w u v) A) Bv) mo) i) (aapp f b)))"
proof -
  have node: "vpair a f \<in> wset A (aapp Bv)"
    using node_mem[OF A Bv a f] by (simp add: elts_wt[OF A Bv])
  have f': "f \<in> elts (aPi (aapp Bv a) (\<lambda>_. aapp (aapp (wV u v) A) Bv))"
    using f by (simp add: kidsT_def)
  have "alam (aapp Bv a) (\<lambda>b. aapp (aapp (aapp (aapp (aapp (wrecV w u v) A) Bv) mo) i) (aapp f b)) =
      alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b))"
    by (rule alam_cong) (simp add: wrecV_app[OF A Bv mo i] aPi_D[OF f'])
  then show ?thesis by (simp add: wmkV_app[OF A Bv a f] wF_unfold[OF node])
qed

end

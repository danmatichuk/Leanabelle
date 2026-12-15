theory CIC_W
  imports CIC_Model CIC_W_Copy
begin

text \<open>
  W-types in the model, without an axiom of their own: the type \<open>WType\<close> is interpreted by the
  copy \<open>wcopy\<close> of the trees (\<open>CIC_W_Copy\<close>), whose membership in the universes follows
  from \<open>U_Pi\<close>, \<open>U_Sigma\<close> and \<open>U_omega\<close>. (The set of trees itself need not be in the
  universes: that would be an axiom of its own, which does not follow from the others, see
  \<open>WTypes/Independence\<close>.) A value of \<open>WType\<close> is the code \<open>wenc t\<close> of a tree
  \<open>t\<close>; \<open>WType.mk\<close> builds the tree of a node from the decoded children and encodes it; the
  recursor decodes and recurses on the tree. \<open>CIC_W_Port\<close> uses the lemmas
  \<open>wV_mem\<close>, \<open>wmkV_mem\<close>, \<open>wrecV_mem\<close>, \<open>wrecV_app\<close>, \<open>wF_mem\<close>, \<open>wrec_iota\<close> and \<open>wV_app\<close>, about
  the types \<open>wT\<close>, \<open>wmkT\<close>, \<open>wrecT\<close>, ...
\<close>

section \<open>The values of \<open>WType\<close>\<close>

definition wtype :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V" where
  "wtype A B = wcopy A B"

lemma elts_wtype: "elts (wtype A B) = wenc B ` wset A B"
  by (auto simp: wtype_def wcopy_def elts_tag wenc_def code_mem)

lemma wenc_inj: "inj_on (wenc B) (wset A B)"
  using code_inj by (auto simp: inj_on_def wenc_def)

lemma wtype_U:
  "A \<in> elts (U n) \<Longrightarrow> (\<And>a. a \<in> elts A \<Longrightarrow> B a \<in> elts (U n)) \<Longrightarrow> wtype A B \<in> elts (U n)"
  unfolding wtype_def by (rule W_copy(2))

definition wdec :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V" where
  "wdec A B = inv_into (wset A B) (wenc B)"

lemma wdec_wenc [simp]: "t \<in> wset A B \<Longrightarrow> wdec A B (wenc B t) = t"
  by (simp add: wdec_def wenc_inj)

lemma wdec_mem: "x \<in> elts (wtype A B) \<Longrightarrow> wdec A B x \<in> wset A B"
  by (auto simp: elts_wtype)

lemma wenc_wdec [simp]: "x \<in> elts (wtype A B) \<Longrightarrow> wenc B (wdec A B x) = x"
  by (auto simp: elts_wtype)

lemma wenc_mem: "t \<in> wset A B \<Longrightarrow> wenc B t \<in> elts (wtype A B)"
  by (simp add: elts_wtype)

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

definition wV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wV u v = alam (sortV (Suc u)) (\<lambda>A. alam (brT v A) (\<lambda>Bv. wt A Bv))"

definition wT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wT u v = aPi (sortV (Suc u)) (\<lambda>A. aPi (brT v A) (\<lambda>_. sortV (Suc (max u v))))"

lemma wV_mem: "wV u v \<in> elts (wT u v)"
  unfolding wV_def wT_def by (intro aPi_I) (rule wt_sort)

lemma wV_app:
  "A \<in> elts (sortV (Suc u)) \<Longrightarrow> Bv \<in> elts (brT v A) \<Longrightarrow> aapp (aapp (wV u v) A) Bv = wt A Bv"
  by (simp add: wV_def)

definition kidsT :: "nat \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "kidsT u v A Bv a = aPi (aapp Bv a) (\<lambda>_. aapp (aapp (wV u v) A) Bv)"

text \<open>The node with label \<open>a\<close> and children \<open>f\<close> (a function into codes).\<close>
definition wnode :: "V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "wnode A B a f = wenc B (vpair a (alam (B a) (\<lambda>b. wdec A B (aapp f b))))"

definition wmkV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wmkV u v = alam (sortV (Suc u)) (\<lambda>A. alam (brT v A) (\<lambda>Bv. alam A (\<lambda>a.
     alam (kidsT u v A Bv a) (\<lambda>f. wnode A (aapp Bv) a f))))"

definition wmkT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "wmkT u v = aPi (sortV (Suc u)) (\<lambda>A. aPi (brT v A) (\<lambda>Bv. aPi A (\<lambda>a.
     aPi (kidsT u v A Bv a) (\<lambda>_. aapp (aapp (wV u v) A) Bv))))"

lemma node_tree:
  assumes a: "a \<in> elts A" and f: "f \<in> elts (aPi (B a) (\<lambda>_. wtype A B))"
  shows "vpair a (alam (B a) (\<lambda>b. wdec A B (aapp f b))) \<in> wset A B"
proof (rule wI[OF a])
  show "alam (B a) (\<lambda>b. wdec A B (aapp f b)) =
      alam (B a) (aapp (alam (B a) (\<lambda>b. wdec A B (aapp f b))))"
    by (rule alam_cong) simp
  fix b assume "b \<in> elts (B a)"
  then show "aapp (alam (B a) (\<lambda>b. wdec A B (aapp f b))) b \<in> wset A B"
    using aPi_D[OF f] by (simp add: wdec_mem)
qed

lemma node_mem:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)" and a: "a \<in> elts A"
    and f: "f \<in> elts (kidsT u v A Bv a)"
  shows "wnode A (aapp Bv) a f \<in> elts (wt A Bv)"
  using f node_tree[OF a, of f "aapp Bv"]
  by (simp add: kidsT_def wV_app[OF A Bv] wnode_def wenc_mem)

lemma wmkV_mem: "wmkV u v \<in> elts (wmkT u v)"
  unfolding wmkV_def wmkT_def by (intro aPi_I) (simp add: wV_app node_mem)

lemma wmkV_app:
  "A \<in> elts (sortV (Suc u)) \<Longrightarrow> Bv \<in> elts (brT v A) \<Longrightarrow> a \<in> elts A \<Longrightarrow> f \<in> elts (kidsT u v A Bv a) \<Longrightarrow>
   aapp (aapp (aapp (aapp (wmkV u v) A) Bv) a) f = wnode A (aapp Bv) a f"
  by (simp add: wmkV_def)

section \<open>The recursor\<close>

text \<open>One step on trees: the minor premise at the label, the codes of the children and the
  results for them.\<close>
definition wG :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> (V \<Rightarrow> V) \<Rightarrow> V \<Rightarrow> V" where
  "wG A Bv i F t = aapp (aapp (aapp i (vfst t))
       (alam (aapp Bv (vfst t)) (\<lambda>b. wenc (aapp Bv) (aapp (vsnd t) b))))
     (alam (aapp Bv (vfst t)) (\<lambda>b. F (aapp (vsnd t) b)))"

definition wFt :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "wFt A Bv i = wfrec (wsub A (aapp Bv)) (wG A Bv i)"

definition wF :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "wF A Bv i x = wFt A Bv i (wdec A (aapp Bv) x)"

lemma wFt_unfold:
  assumes t: "vpair a f \<in> wset A (aapp Bv)"
  shows "wFt A Bv i (vpair a f) =
    aapp (aapp (aapp i a) (alam (aapp Bv a) (\<lambda>b. wenc (aapp Bv) (aapp f b))))
      (alam (aapp Bv a) (\<lambda>b. wFt A Bv i (aapp f b)))"
proof -
  have "alam (aapp Bv a) (\<lambda>b. Wfrec.cut (wFt A Bv i) (wsub A (aapp Bv)) (vpair a f) (aapp f b)) =
      alam (aapp Bv a) (\<lambda>b. wFt A Bv i (aapp f b))"
  proof (rule alam_cong)
    fix b assume "b \<in> elts (aapp Bv a)"
    with t have "(aapp f b, vpair a f) \<in> wsub A (aapp Bv)" by (auto simp: wsub_def)
    then show "Wfrec.cut (wFt A Bv i) (wsub A (aapp Bv)) (vpair a f) (aapp f b) = wFt A Bv i (aapp f b)"
      by (simp add: Wfrec.cut_apply)
  qed
  then show ?thesis
    using wfrec[OF wf_wsub, of A "aapp Bv" "wG A Bv i" "vpair a f"]
    by (simp add: wFt_def wG_def)
qed

lemma wF_unfold:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)" and a: "a \<in> elts A"
    and f: "f \<in> elts (kidsT u v A Bv a)"
  shows "wF A Bv i (wnode A (aapp Bv) a f) = aapp (aapp (aapp i a) f) (alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b)))"
proof -
  have f': "f \<in> elts (aPi (aapp Bv a) (\<lambda>_. wt A Bv))"
    using f by (simp add: kidsT_def wV_app[OF A Bv])
  let ?g = "alam (aapp Bv a) (\<lambda>b. wdec A (aapp Bv) (aapp f b))"
  have t: "vpair a ?g \<in> wset A (aapp Bv)" by (rule node_tree[OF a f'])
  have "alam (aapp Bv a) (\<lambda>b. wenc (aapp Bv) (aapp ?g b)) = f"
    by (subst alam_aapp[OF f', symmetric]) (rule alam_cong, simp add: aPi_D[OF f'])
  moreover have "alam (aapp Bv a) (\<lambda>b. wFt A Bv i (aapp ?g b)) = alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b))"
    by (rule alam_cong) (simp add: wF_def)
  ultimately show ?thesis
    by (simp add: wF_def wnode_def t wFt_unfold[OF t])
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
    and i: "i \<in> elts (wminT u v A Bv mo)" and x: "x \<in> elts (wt A Bv)"
  shows "wF A Bv i x \<in> elts (aapp mo x)"
proof -
  have "wFt A Bv i t \<in> elts (aapp mo (wenc (aapp Bv) t))" if "t \<in> wset A (aapp Bv)" for t
    using that
  proof (induction rule: wset.induct)
    case (wI a g)
    have tw: "vpair a g \<in> wset A (aapp Bv)"
      using wI.hyps wI.IH by (blast intro: wset.wI)
    let ?f = "alam (aapp Bv a) (\<lambda>b. wenc (aapp Bv) (aapp g b))"
    have fk: "?f \<in> elts (kidsT u v A Bv a)"
      unfolding kidsT_def wV_app[OF A Bv] by (rule aPi_I) (simp add: wenc_mem wI.hyps(3))
    have rs: "alam (aapp Bv a) (\<lambda>b. wFt A Bv i (aapp g b)) \<in> elts (aPi (aapp Bv a) (\<lambda>b. aapp mo (aapp ?f b)))"
      by (rule aPi_I) (simp add: wI.IH)
    have node: "wnode A (aapp Bv) a ?f = wenc (aapp Bv) (vpair a g)"
    proof -
      have "alam (aapp Bv a) (\<lambda>b. wdec A (aapp Bv) (aapp ?f b)) = alam (aapp Bv a) (aapp g)"
        by (rule alam_cong) (simp add: wI.hyps(3))
      then show ?thesis using wI.hyps(2) by (simp add: wnode_def)
    qed
    from aPi_D[OF aPi_D[OF aPi_D[OF i[unfolded wminT_def] wI.hyps(1)] fk] rs]
    show ?case by (simp add: wFt_unfold[OF tw] wmkV_app[OF A Bv wI.hyps(1) fk] node)
  qed
  moreover from x have "wdec A (aapp Bv) x \<in> wset A (aapp Bv)" by (rule wdec_mem)
  ultimately show ?thesis using x by (fastforce simp: wF_def)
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

lemma wrec_iota:
  assumes A: "A \<in> elts (sortV (Suc u))" and Bv: "Bv \<in> elts (brT v A)"
    and mo: "mo \<in> elts (wmoT w u v A Bv)" and i: "i \<in> elts (wminT u v A Bv mo)"
    and a: "a \<in> elts A" and f: "f \<in> elts (kidsT u v A Bv a)"
  shows "wF A Bv i (aapp (aapp (aapp (aapp (wmkV u v) A) Bv) a) f) =
    aapp (aapp (aapp i a) f) (alam (aapp Bv a) (\<lambda>b.
      aapp (aapp (aapp (aapp (aapp (wrecV w u v) A) Bv) mo) i) (aapp f b)))"
proof -
  have f': "f \<in> elts (aPi (aapp Bv a) (\<lambda>_. aapp (aapp (wV u v) A) Bv))"
    using f by (simp add: kidsT_def)
  have "alam (aapp Bv a) (\<lambda>b. aapp (aapp (aapp (aapp (aapp (wrecV w u v) A) Bv) mo) i) (aapp f b)) =
      alam (aapp Bv a) (\<lambda>b. wF A Bv i (aapp f b))"
    by (rule alam_cong) (simp add: wrecV_app[OF A Bv mo i] aPi_D[OF f'])
  then show ?thesis by (simp add: wmkV_app[OF A Bv a f] wF_unfold[OF A Bv a f])
qed

end

theory CIC_Quot
  imports CIC_Acc
begin

text \<open>
  Quotients: the values in the model of Lean's \<open>Quot\<close>, \<open>Quot.mk\<close>, \<open>Quot.lift\<close> and \<open>Quot.ind\<close>,
  with their types, the equation by which \<open>Quot.lift\<close> computes, and the axiom \<open>Quot.sound\<close>.

  The quotient of a type by a relation is the set of the representatives of the classes of the
  least equivalence relation that contains it, one chosen for each class. A representative \<open>a\<close>
  is taken as the pair \<open>\<langle>a, 0\<rangle>\<close>, so that the quotient is a function from the type to
  propositions, and lies in the sort of the type by the closure of the universes under function
  spaces. A type that is a proposition is its own quotient: it has one element at most, and
  the quotient has to be a proposition again.
\<close>

section \<open>Classes and their representatives\<close>

text \<open>\<open>r a b\<close>, for a relation of the model on the type \<open>A\<close>.\<close>
definition qrel :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> bool" where
  "qrel A R a b \<equiv> a \<in> elts A \<and> b \<in> elts A \<and> aapp (aapp R a) b = 1"

definition qeq :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> bool" where
  "qeq A R = equivclp (qrel A R)"

lemma qeq_refl [simp]: "qeq A R a a"
  by (simp add: qeq_def)

lemma qeq_sym: "qeq A R a b \<Longrightarrow> qeq A R b a"
  unfolding qeq_def by (rule equivclp_sym)

lemma qeq_trans: "qeq A R a b \<Longrightarrow> qeq A R b c \<Longrightarrow> qeq A R a c"
  unfolding qeq_def by (rule equivclp_trans)

lemma qrel_qeq: "qrel A R a b \<Longrightarrow> qeq A R a b"
  unfolding qeq_def by (rule r_into_equivclp)

text \<open>What respects the relation respects the equivalence.\<close>
lemma qeq_resp:
  assumes r: "\<And>a b. qrel A R a b \<Longrightarrow> g a = g b" and e: "qeq A R a b"
  shows "g a = g b"
  using e unfolding qeq_def by (induction rule: equivclp_induct) (auto dest: r)

definition qrep :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "qrep A R a = (SOME b. b \<in> elts A \<and> qeq A R a b)"

lemma qrep:
  assumes "a \<in> elts A"
  shows "qrep A R a \<in> elts A" and "qeq A R a (qrep A R a)"
proof -
  from assms have "a \<in> elts A \<and> qeq A R a a" by simp
  from someI[of "\<lambda>b. b \<in> elts A \<and> qeq A R a b", OF this]
  show "qrep A R a \<in> elts A" and "qeq A R a (qrep A R a)" by (simp_all add: qrep_def)
qed

lemma qrep_eq: "qeq A R a b \<Longrightarrow> qrep A R a = qrep A R b"
proof -
  assume e: "qeq A R a b"
  have "(\<lambda>c. c \<in> elts A \<and> qeq A R a c) = (\<lambda>c. c \<in> elts A \<and> qeq A R b c)"
    using e by (auto intro: qeq_sym qeq_trans)
  then show ?thesis by (simp add: qrep_def)
qed

lemma qrep_idem: "a \<in> elts A \<Longrightarrow> qrep A R (qrep A R a) = qrep A R a"
  using qrep_eq[OF qrep(2), of a A R] by simp

section \<open>The quotient\<close>

definition qmk :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "qmk A R a = (if A \<in> elts Props then a else vpair (qrep A R a) 0)"

definition quotS :: "V \<Rightarrow> V \<Rightarrow> V" where
  "quotS A R =
     (if A \<in> elts Props then A else alam A (\<lambda>a. if qrep A R a = a then 1 else 0))"

text \<open>The element of the type that an element of the quotient stands for.\<close>
definition qout :: "V \<Rightarrow> V \<Rightarrow> V" where
  "qout A q = (if A \<in> elts Props then q else vfst q)"

lemma quotS_iff: "q \<in> elts (quotS A R) \<longleftrightarrow> (\<exists>a \<in> elts A. q = qmk A R a)"
proof (cases "A \<in> elts Props")
  case True
  then show ?thesis by (simp add: quotS_def qmk_def)
next
  case False
  show ?thesis
  proof
    assume "q \<in> elts (quotS A R)"
    with False obtain a y where "q = vpair a y" "a \<in> elts A"
      "y \<in> elts (if qrep A R a = a then 1 else 0)"
      by (auto simp: quotS_def elts_alam)
    with False show "\<exists>a \<in> elts A. q = qmk A R a"
      by (intro bexI[of _ a]) (auto simp: qmk_def split: if_splits)
  next
    assume "\<exists>a \<in> elts A. q = qmk A R a"
    then obtain a where a: "a \<in> elts A" and q: "q = qmk A R a" by blast
    from False q qrep(1)[OF a, of R] qrep_idem[OF a, of R] show "q \<in> elts (quotS A R)"
      by (auto simp: quotS_def qmk_def elts_alam)
  qed
qed

lemma qmk_mem: "a \<in> elts A \<Longrightarrow> qmk A R a \<in> elts (quotS A R)"
  by (auto simp: quotS_iff)

text \<open>The quotient lies in the sort of the type.\<close>
lemma quotS_sort:
  assumes A: "A \<in> elts (sortV u)"
  shows "quotS A R \<in> elts (sortV u)"
proof (cases "A \<in> elts Props")
  case True
  with A show ?thesis by (simp add: quotS_def)
next
  case False
  with A obtain n where u: "u = Suc n" by (cases u) (auto simp: sortV_def)
  with A have An: "A \<in> elts (U n)" by (simp add: sortV_def)
  have "alam A (\<lambda>a. if qrep A R a = a then 1 else 0) \<in> elts (aPi A (\<lambda>_. Props))"
    by (intro aPi_I) simp
  moreover have "aPi A (\<lambda>_. Props) \<in> elts (U n)"
    by (rule U_Pi[OF An]) (rule Props_in_U)
  ultimately have "alam A (\<lambda>a. if qrep A R a = a then 1 else 0) \<in> elts (U n)"
    by (rule U_elem)
  with False u show ?thesis by (simp add: quotS_def sortV_def)
qed

text \<open>Related elements have the same class: what \<open>Quot.sound\<close> says.\<close>
lemma qmk_sound: "qrel A R a b \<Longrightarrow> qmk A R a = qmk A R b"
  using qrep_eq[OF qrel_qeq, of A R a b] by (simp add: qmk_def)

lemma qmk_eq: "qeq A R a b \<Longrightarrow> A \<notin> elts Props \<Longrightarrow> qmk A R a = qmk A R b"
  using qrep_eq[of A R a b] by (simp add: qmk_def)

lemma qout_qmk: "qout A (qmk A R a) = (if A \<in> elts Props then a else qrep A R a)"
  by (simp add: qout_def qmk_def)

lemma qout_mem: "q \<in> elts (quotS A R) \<Longrightarrow> qout A q \<in> elts A"
  by (auto simp: quotS_iff qout_qmk qrep(1))

lemma qmk_qout: "q \<in> elts (quotS A R) \<Longrightarrow> qmk A R (qout A q) = q"
  by (auto simp: quotS_iff qout_qmk qmk_def qrep_idem)

text \<open>A function that respects the relation has the same value at the representative.\<close>
lemma qout_resp:
  assumes "\<And>a b. qrel A R a b \<Longrightarrow> g a = g b" and "a \<in> elts A"
  shows "g (qout A (qmk A R a)) = g a"
  using qeq_resp[of A R g a "qrep A R a", OF assms(1) qrep(2)[OF assms(2)]]
  by (simp add: qout_qmk)

section \<open>\<open>Quot\<close> and \<open>Quot.mk\<close>\<close>

lemma aPi_eq_one: "(\<And>a. a \<in> elts A \<Longrightarrow> B a = 1) \<Longrightarrow> aPi A B = 1"
  by (subst aPi_Props) auto

definition quotT :: "nat \<Rightarrow> V" where
  "quotT u = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>_. sortV u))"

definition quotV :: "nat \<Rightarrow> V" where
  "quotV u = alam (sortV u) (\<lambda>A. alam (relT A) (\<lambda>R. quotS A R))"

lemma quotV_mem: "quotV u \<in> elts (quotT u)"
  unfolding quotV_def quotT_def by (intro aPi_I) (rule quotS_sort)

lemma quotV_app:
  "A \<in> elts (sortV u) \<Longrightarrow> R \<in> elts (relT A) \<Longrightarrow> aapp (aapp (quotV u) A) R = quotS A R"
  by (simp add: quotV_def)

definition quotmkT :: "nat \<Rightarrow> V" where
  "quotmkT u = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi A (\<lambda>_. aapp (aapp (quotV u) A) R)))"

definition quotmkV :: "nat \<Rightarrow> V" where
  "quotmkV u = alam (sortV u) (\<lambda>A. alam (relT A) (\<lambda>R. alam A (\<lambda>a. qmk A R a)))"

lemma quotmkV_mem: "quotmkV u \<in> elts (quotmkT u)"
  unfolding quotmkV_def quotmkT_def by (intro aPi_I) (simp add: quotV_app qmk_mem)

lemma quotmkV_app:
  "A \<in> elts (sortV u) \<Longrightarrow> R \<in> elts (relT A) \<Longrightarrow> a \<in> elts A \<Longrightarrow>
   aapp (aapp (aapp (quotmkV u) A) R) a = qmk A R a"
  by (simp add: quotmkV_def)

section \<open>\<open>Quot.lift\<close>\<close>

text \<open>The type of proofs that \<open>f\<close> respects the relation, for \<open>f\<close> into a type of level \<open>v\<close>.\<close>
definition respT :: "nat \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "respT v A R B f = aPi A (\<lambda>a. aPi A (\<lambda>b. aPi (aapp (aapp R a) b) (\<lambda>_.
     aapp (aapp (aapp (eqV v) B) (aapp f a)) (aapp f b))))"

lemma respT_D:
  assumes B: "B \<in> elts (sortV v)" and f: "f \<in> elts (aPi A (\<lambda>_. B))"
    and h: "h \<in> elts (respT v A R B f)" and r: "qrel A R a b"
  shows "aapp f a = aapp f b"
proof -
  from r have a: "a \<in> elts A" and b: "b \<in> elts A" and "0 \<in> elts (aapp (aapp R a) b)"
    by (simp_all add: qrel_def)
  from aPi_D[OF aPi_D[OF aPi_D[OF h[unfolded respT_def] a] b] this]
    eqV_app[OF B aPi_D[OF f a] aPi_D[OF f b]]
  show ?thesis by (auto split: if_splits)
qed

definition quotliftT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "quotliftT u v = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi (sortV v) (\<lambda>B.
     aPi (aPi A (\<lambda>_. B)) (\<lambda>f. aPi (respT v A R B f) (\<lambda>_.
       aPi (aapp (aapp (quotV u) A) R) (\<lambda>_. B))))))"

definition quotliftV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "quotliftV u v = alam (sortV u) (\<lambda>A. alam (relT A) (\<lambda>R. alam (sortV v) (\<lambda>B.
     alam (aPi A (\<lambda>_. B)) (\<lambda>f. alam (respT v A R B f) (\<lambda>_.
       alam (aapp (aapp (quotV u) A) R) (\<lambda>q. aapp f (qout A q)))))))"

lemma quotliftV_mem: "quotliftV u v \<in> elts (quotliftT u v)"
  unfolding quotliftV_def quotliftT_def
proof (intro aPi_I)
  fix A R B f q
  assume A: "A \<in> elts (sortV u)" and R: "R \<in> elts (relT A)"
    and f: "f \<in> elts (aPi A (\<lambda>_. B))" and q: "q \<in> elts (aapp (aapp (quotV u) A) R)"
  from q have "qout A q \<in> elts A" by (simp add: quotV_app[OF A R] qout_mem)
  from aPi_D[OF f this] show "aapp f (qout A q) \<in> elts B" .
qed

lemma quotliftV_app:
  assumes "A \<in> elts (sortV u)" "R \<in> elts (relT A)" "B \<in> elts (sortV v)"
    "f \<in> elts (aPi A (\<lambda>_. B))" "h \<in> elts (respT v A R B f)"
    "q \<in> elts (aapp (aapp (quotV u) A) R)"
  shows "aapp (aapp (aapp (aapp (aapp (aapp (quotliftV u v) A) R) B) f) h) q = aapp f (qout A q)"
  using assms by (simp add: quotliftV_def)

text \<open>How \<open>Quot.lift\<close> computes: at \<open>Quot.mk r a\<close> it is \<open>f a\<close>.\<close>
lemma quotlift_iota:
  assumes A: "A \<in> elts (sortV u)" and R: "R \<in> elts (relT A)" and B: "B \<in> elts (sortV v)"
    and f: "f \<in> elts (aPi A (\<lambda>_. B))" and h: "h \<in> elts (respT v A R B f)" and a: "a \<in> elts A"
  shows "aapp (aapp (aapp (aapp (aapp (aapp (quotliftV u v) A) R) B) f) h)
           (aapp (aapp (aapp (quotmkV u) A) R) a) = aapp f a"
proof -
  have q: "qmk A R a \<in> elts (aapp (aapp (quotV u) A) R)"
    by (simp add: quotV_app[OF A R] qmk_mem[OF a])
  have "aapp f (qout A (qmk A R a)) = aapp f a"
    by (rule qout_resp[where g = "aapp f", OF respT_D[OF B f h] a])
  with quotliftV_app[OF A R B f h q] show ?thesis by (simp add: quotmkV_app[OF A R a])
qed

section \<open>\<open>Quot.ind\<close>\<close>

text \<open>The statement of \<open>Quot.ind\<close>. It is a proposition, and it holds; a proof of it is \<open>0\<close>.\<close>
definition quotindT :: "nat \<Rightarrow> V" where
  "quotindT u = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R.
     aPi (aPi (aapp (aapp (quotV u) A) R) (\<lambda>_. Props)) (\<lambda>mo.
       aPi (aPi A (\<lambda>a. aapp mo (aapp (aapp (aapp (quotmkV u) A) R) a))) (\<lambda>_.
         aPi (aapp (aapp (quotV u) A) R) (\<lambda>q. aapp mo q)))))"

lemma quotind_holds: "quotindT u = 1"
  unfolding quotindT_def
proof (intro aPi_eq_one)
  fix A R mo m q
  assume A: "A \<in> elts (sortV u)" and R: "R \<in> elts (relT A)"
    and mo: "mo \<in> elts (aPi (aapp (aapp (quotV u) A) R) (\<lambda>_. Props))"
    and m: "m \<in> elts (aPi A (\<lambda>a. aapp mo (aapp (aapp (aapp (quotmkV u) A) R) a)))"
    and q: "q \<in> elts (aapp (aapp (quotV u) A) R)"
  from q obtain a where a: "a \<in> elts A" and qa: "q = qmk A R a"
    by (auto simp: quotV_app[OF A R] quotS_iff)
  from aPi_D[OF m a] have "aapp mo q \<noteq> 0" by (auto simp: quotmkV_app[OF A R a] qa)
  with aPi_D[OF mo q] show "aapp mo q = 1" by simp
qed

section \<open>\<open>Quot.sound\<close>\<close>

text \<open>The statement of the axiom \<open>Quot.sound\<close>. It holds.\<close>
definition quotsoundT :: "nat \<Rightarrow> V" where
  "quotsoundT u = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi A (\<lambda>a. aPi A (\<lambda>b.
     aPi (aapp (aapp R a) b) (\<lambda>_.
       aapp (aapp (aapp (eqV u) (aapp (aapp (quotV u) A) R))
         (aapp (aapp (aapp (quotmkV u) A) R) a)) (aapp (aapp (aapp (quotmkV u) A) R) b))))))"

lemma quotsound_holds: "quotsoundT u = 1"
  unfolding quotsoundT_def
proof (intro aPi_eq_one)
  fix A R a b h
  assume A: "A \<in> elts (sortV u)" and R: "R \<in> elts (relT A)" and a: "a \<in> elts A" and b: "b \<in> elts A"
    and h: "h \<in> elts (aapp (aapp R a) b)"
  from h relT_Props[OF R a b] have "aapp (aapp R a) b = 1" by auto
  with a b have "qmk A R a = qmk A R b" by (intro qmk_sound) (simp add: qrel_def)
  with eqV_app[OF quotS_sort[OF A] qmk_mem[OF a] qmk_mem[OF b], of R R]
  show "aapp (aapp (aapp (eqV u) (aapp (aapp (quotV u) A) R))
         (aapp (aapp (aapp (quotmkV u) A) R) a)) (aapp (aapp (aapp (quotmkV u) A) R) b) = 1"
    by (simp add: quotV_app[OF A R] quotmkV_app[OF A R])
qed

end

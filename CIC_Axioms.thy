theory CIC_Axioms
  imports CIC_Bridge
begin

text \<open>
  Axioms of Lean that hold in the model. Each is stated for the value that the model gives to
  the constants in it, when these are implemented as in the namespace \<open>Impl\<close> on the Lean side.
\<close>

lemma aPi_const_nonempty: "aPi A (\<lambda>_. B) \<noteq> 0 \<longleftrightarrow> A = 0 \<or> B \<noteq> 0"
  by (auto simp: aPi_nonempty V_nonempty[of A])

lemma aPi_const_empty: "aPi A (\<lambda>_. B) = 0 \<longleftrightarrow> A \<noteq> 0 \<and> B = 0"
  using aPi_const_nonempty[of A B] by blast

lemma Props_proof: "X \<in> elts Props \<Longrightarrow> X \<noteq> 0 \<Longrightarrow> 0 \<in> elts X"
  by auto

text \<open>\<open>Iff a b\<close> as \<open>\<forall>p : Prop, ((a \<rightarrow> b) \<rightarrow> (b \<rightarrow> a) \<rightarrow> p) \<rightarrow> p\<close>.\<close>
definition iffV :: V where
  "iffV = alam Props (\<lambda>a. alam Props (\<lambda>b. aPi Props (\<lambda>p.
     aPi (aPi (aPi a (\<lambda>_. b)) (\<lambda>_. aPi (aPi b (\<lambda>_. a)) (\<lambda>_. p))) (\<lambda>_. p))))"

lemma iffV_eq:
  assumes a: "a \<in> elts Props" and b: "b \<in> elts Props"
    and i: "aapp (aapp iffV a) b \<noteq> 0"
  shows "a = b"
proof -
  from i a b have "aPi Props (\<lambda>p.
     aPi (aPi (aPi a (\<lambda>_. b)) (\<lambda>_. aPi (aPi b (\<lambda>_. a)) (\<lambda>_. p))) (\<lambda>_. p)) \<noteq> 0"
    by (simp add: iffV_def)
  then have "aPi (aPi (aPi a (\<lambda>_. b)) (\<lambda>_. aPi (aPi b (\<lambda>_. a)) (\<lambda>_. 0))) (\<lambda>_. 0) \<noteq> 0"
    unfolding aPi_nonempty[of Props] by simp
  then have "(a \<noteq> 0 \<longrightarrow> b \<noteq> 0) \<and> (b \<noteq> 0 \<longrightarrow> a \<noteq> 0)"
    by (auto simp: aPi_const_nonempty aPi_const_empty)
  with a b show ?thesis by auto
qed

text \<open>\<open>propext : \<forall>{a b : Prop}, (a \<leftrightarrow> b) \<rightarrow> a = b\<close>\<close>
lemma propext_holds:
  "0 \<in> elts (aPi Props (\<lambda>a. aPi Props (\<lambda>b.
     aPi (aapp (aapp iffV a) b) (\<lambda>_. aapp (aapp (aapp (eqV (Suc 0)) Props) a) b))))"
proof (rule Props_proof)
  have P: "Props \<in> elts (sortV (Suc 0))" by (simp add: sortV_def Props_in_U)
  have eq: "aapp (aapp (aapp (eqV (Suc 0)) Props) a) b = (if a = b then 1 else 0)"
    if "a \<in> elts Props" "b \<in> elts Props" for a b
    using eqV_app[OF P that] .
  show "aPi Props (\<lambda>a. aPi Props (\<lambda>b.
     aPi (aapp (aapp iffV a) b) (\<lambda>_. aapp (aapp (aapp (eqV (Suc 0)) Props) a) b))) \<in> elts Props"
    by (intro aPi_Props_mem) (simp add: eq)
  show "aPi Props (\<lambda>a. aPi Props (\<lambda>b.
     aPi (aapp (aapp iffV a) b) (\<lambda>_. aapp (aapp (aapp (eqV (Suc 0)) Props) a) b))) \<noteq> 0"
    unfolding aPi_nonempty[of Props] aPi_const_nonempty
  proof (intro ballI)
    fix a b assume ab: "a \<in> elts Props" "b \<in> elts Props"
    show "aapp (aapp iffV a) b = 0 \<or> aapp (aapp (aapp (eqV (Suc 0)) Props) a) b \<noteq> 0"
      using iffV_eq[OF ab] by (auto simp: eq[OF ab])
  qed
qed

text \<open>\<open>False\<close> as \<open>\<forall>p : Prop, p\<close>: it is the proposition that does not hold.\<close>
lemma falseV_PRP: "PRP (aPi Props (\<lambda>p. p)) False"
  by (auto simp: PRP_def aPi_nonempty)

end

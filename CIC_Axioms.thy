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

section \<open>The connectives, as implemented\<close>

lemma falseV_PRP: "PRP (aPi Props (\<lambda>p. p)) False"
  by (auto simp: PRP_def aPi_nonempty intro: aPi_Props_mem)

lemma trueV_PRP: "PRP (aPi Props (\<lambda>p. aPi p (\<lambda>_. p))) True"
proof -
  have "aPi Props (\<lambda>p. aPi p (\<lambda>_. p)) \<in> elts Props" by (intro aPi_Props_mem) simp
  moreover have "aPi Props (\<lambda>p. aPi p (\<lambda>_. p)) \<noteq> 0"
    unfolding aPi_nonempty[of Props] by (auto simp: aPi_const_nonempty)
  ultimately show ?thesis by (simp add: PRP_def)
qed

text \<open>\<open>Or a b\<close> as \<open>\<forall>p : Prop, (a \<rightarrow> p) \<rightarrow> (b \<rightarrow> p) \<rightarrow> p\<close>\<close>
definition orV :: V where
  "orV = alam Props (\<lambda>a. alam Props (\<lambda>b. aPi Props (\<lambda>p.
     aPi (aPi a (\<lambda>_. p)) (\<lambda>_. aPi (aPi b (\<lambda>_. p)) (\<lambda>_. p)))))"

lemma orV_PRP:
  assumes "PRP A p" "PRP B q"
  shows "PRP (aapp (aapp orV A) B) (p \<or> q)"
proof -
  from assms have A: "A \<in> elts Props" and B: "B \<in> elts Props"
    and p: "p = (A \<noteq> 0)" and q: "q = (B \<noteq> 0)" by (auto simp: PRP_def)
  have "aPi Props (\<lambda>r. aPi (aPi A (\<lambda>_. r)) (\<lambda>_. aPi (aPi B (\<lambda>_. r)) (\<lambda>_. r))) \<in> elts Props"
    by (intro aPi_Props_mem) simp
  moreover have "(aPi Props (\<lambda>r. aPi (aPi A (\<lambda>_. r)) (\<lambda>_. aPi (aPi B (\<lambda>_. r)) (\<lambda>_. r))) \<noteq> 0)
      = (A \<noteq> 0 \<or> B \<noteq> 0)"
    unfolding aPi_nonempty[of Props] by (auto simp: aPi_const_nonempty aPi_const_empty)
  ultimately show ?thesis using A B by (simp add: PRP_def orV_def p q)
qed

text \<open>\<open>And a b\<close> as \<open>\<forall>p : Prop, (a \<rightarrow> b \<rightarrow> p) \<rightarrow> p\<close>\<close>
definition andV :: V where
  "andV = alam Props (\<lambda>a. alam Props (\<lambda>b. aPi Props (\<lambda>p.
     aPi (aPi a (\<lambda>_. aPi b (\<lambda>_. p))) (\<lambda>_. p))))"

lemma andV_PRP:
  assumes "PRP A p" "PRP B q"
  shows "PRP (aapp (aapp andV A) B) (p \<and> q)"
proof -
  from assms have A: "A \<in> elts Props" and B: "B \<in> elts Props"
    and p: "p = (A \<noteq> 0)" and q: "q = (B \<noteq> 0)" by (auto simp: PRP_def)
  have "aPi Props (\<lambda>r. aPi (aPi A (\<lambda>_. aPi B (\<lambda>_. r))) (\<lambda>_. r)) \<in> elts Props"
    by (intro aPi_Props_mem) simp
  moreover have "(aPi Props (\<lambda>r. aPi (aPi A (\<lambda>_. aPi B (\<lambda>_. r))) (\<lambda>_. r)) \<noteq> 0)
      = (A \<noteq> 0 \<and> B \<noteq> 0)"
    unfolding aPi_nonempty[of Props] by (auto simp: aPi_const_nonempty aPi_const_empty)
  ultimately show ?thesis using A B by (simp add: PRP_def andV_def p q)
qed

lemma iffV_PRP:
  assumes "PRP A p" "PRP B q"
  shows "PRP (aapp (aapp iffV A) B) (p \<longleftrightarrow> q)"
proof -
  from assms have A: "A \<in> elts Props" and B: "B \<in> elts Props"
    and p: "p = (A \<noteq> 0)" and q: "q = (B \<noteq> 0)" by (auto simp: PRP_def)
  let ?X = "aPi Props (\<lambda>r. aPi (aPi (aPi A (\<lambda>_. B)) (\<lambda>_. aPi (aPi B (\<lambda>_. A)) (\<lambda>_. r))) (\<lambda>_. r))"
  have "?X \<in> elts Props" by (intro aPi_Props_mem) simp
  moreover have "(?X \<noteq> 0) = ((A \<noteq> 0) = (B \<noteq> 0))"
    unfolding aPi_nonempty[of Props] by (auto simp: aPi_const_nonempty aPi_const_empty)
  ultimately show ?thesis using A B by (simp add: PRP_def iffV_def p q)
qed

text \<open>\<open>Exists p\<close> as \<open>\<forall>q : Prop, (\<forall>x, p x \<rightarrow> q) \<rightarrow> q\<close>, over a type in \<open>Sort u\<close>\<close>
definition exV :: "nat \<Rightarrow> V" where
  "exV u = alam (sortV u) (\<lambda>T. alam (aPi T (\<lambda>_. Props)) (\<lambda>P. aPi Props (\<lambda>q.
     aPi (aPi T (\<lambda>x. aPi (aapp P x) (\<lambda>_. q))) (\<lambda>_. q))))"

lemma exV_PRP:
  assumes T: "tyemb T e" and Ts: "T \<in> elts (sortV u)"
    and b: "\<And>x a. EMB x T e a \<Longrightarrow> PRP (F x) (Q a)"
  shows "PRP (aapp (aapp (exV u) T) (alam T F)) (\<exists>a. Q a)"
proof -
  have 1: "F (e a) \<in> elts Props \<and> (F (e a) \<noteq> 0) = Q a" for a
    using b[of "e a" a] T by (simp add: EMB_def PRP_def)
  have el: "elts T = range e" using T by (simp add: tyemb_def)
  have F: "F x \<in> elts Props" if "x \<in> elts T" for x using that 1 el by auto
  have P: "alam T F \<in> elts (aPi T (\<lambda>_. Props))" by (intro aPi_I F)
  have K: "aPi T (\<lambda>x. aPi (aapp (alam T F) x) (\<lambda>_. q)) = aPi T (\<lambda>x. aPi (F x) (\<lambda>_. q))" for q
    by (rule aPi_cong) simp
  let ?X = "aPi Props (\<lambda>q. aPi (aPi T (\<lambda>x. aPi (F x) (\<lambda>_. q))) (\<lambda>_. q))"
  have "?X \<in> elts Props" by (intro aPi_Props_mem) simp
  moreover have "(?X \<noteq> 0) = (\<exists>x \<in> elts T. F x \<noteq> 0)"
    unfolding aPi_nonempty[of Props]
    by (auto simp: aPi_const_nonempty aPi_const_empty aPi_nonempty[of T])
  moreover have "(\<exists>x \<in> elts T. F x \<noteq> 0) = (\<exists>a. Q a)" using 1 el by auto
  ultimately show ?thesis using Ts P by (simp add: PRP_def exV_def K)
qed

end

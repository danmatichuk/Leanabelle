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

section \<open>Function extensionality\<close>

text \<open>
  Lean proves \<open>funext\<close> from quotients, which the model does not have. But functions in the
  model are extensional, so the statement holds there, and \<open>funext\<close> can be added as an axiom
  with this proof. Its type, as Lean exports it:
  \<open>\<forall>{\<alpha> : Sort u} {\<beta> : \<alpha> \<rightarrow> Sort v} {f g : (x : \<alpha>) \<rightarrow> \<beta> x}, (\<forall>x, f x = g x) \<rightarrow> f = g\<close>
\<close>
definition funext_ty :: expr where
  "funext_ty =
     ForallE (Sort (level.Param (Name STR ''u'')))
      (ForallE (ForallE (BVar 0) (Sort (level.Param (Name STR ''v''))))
        (ForallE (ForallE (BVar 1) (App (BVar 1) (BVar 0)))
          (ForallE (ForallE (BVar 2) (App (BVar 2) (BVar 0)))
            (ForallE
              (ForallE (BVar 3)
                (App (App (App (Const (Name STR ''Eq'') [level.Param (Name STR ''v'')]) (App (BVar 3) (BVar 0)))
                       (App (BVar 2) (BVar 0)))
                  (App (BVar 1) (BVar 0))))
              (App (App (App (Const (Name STR ''Eq'') [level.IMax (level.Param (Name STR ''u'')) (level.Param (Name STR ''v''))])
                          (ForallE (BVar 4) (App (BVar 4) (BVar 0))))
                     (BVar 2))
                (BVar 1))))))"

lemma aPi_one: "(\<And>a. a \<in> elts A \<Longrightarrow> B a = 1) \<Longrightarrow> aPi A B = 1"
  by (subst aPi_Props) auto

lemma funext_holds:
  assumes bv: "base_vals M"
  shows "0 \<in> elts (interp M \<sigma> funext_ty \<rho> [])"
proof -
  let ?u = "\<sigma> (Name STR ''u'')" and ?v = "\<sigma> (Name STR ''v'')"
  let ?w = "if ?v = 0 then 0 else max ?u ?v"
  from bv have eq: "\<And>n. m_const M (Name STR ''Eq'') [n] = eqV n" by (simp add: base_vals_def)
  have "interp M \<sigma> funext_ty \<rho> [] =
    aPi (sortV ?u) (\<lambda>A. aPi (aPi A (\<lambda>_. sortV ?v)) (\<lambda>B.
      aPi (aPi A (\<lambda>x. aapp B x)) (\<lambda>f. aPi (aPi A (\<lambda>x. aapp B x)) (\<lambda>g.
        aPi (aPi A (\<lambda>x. aapp (aapp (aapp (eqV ?v) (aapp B x)) (aapp f x)) (aapp g x)))
          (\<lambda>_. aapp (aapp (aapp (eqV ?w) (aPi A (\<lambda>x. aapp B x))) f) g)))))"
    by (simp add: funext_ty_def eq)
  also have "\<dots> = 1"
  proof (intro aPi_one)
    fix A B f g h
    assume A: "A \<in> elts (sortV ?u)" and B: "B \<in> elts (aPi A (\<lambda>_. sortV ?v))"
      and f: "f \<in> elts (aPi A (\<lambda>x. aapp B x))" and g: "g \<in> elts (aPi A (\<lambda>x. aapp B x))"
      and h: "h \<in> elts (aPi A (\<lambda>x. aapp (aapp (aapp (eqV ?v) (aapp B x)) (aapp f x)) (aapp g x)))"
    have Bx: "aapp B x \<in> elts (sortV ?v)" if "x \<in> elts A" for x using aPi_D[OF B that] .
    have "aapp f x = aapp g x" if x: "x \<in> elts A" for x
    proof -
      from aPi_D[OF h x] eqV_app[OF Bx[OF x] aPi_D[OF f x] aPi_D[OF g x]]
      show ?thesis by (auto split: if_splits)
    qed
    with f g have "f = g" by (rule alam_eqI)
    moreover have "aPi A (\<lambda>x. aapp B x) \<in> elts (sortV ?w)"
      using sortV_Pi[OF A Bx] by simp
    ultimately show "aapp (aapp (aapp (eqV ?w) (aPi A (\<lambda>x. aapp B x))) f) g = 1"
      using eqV_app[of "aPi A (\<lambda>x. aapp B x)" ?w f g] f g by simp
  qed
  finally show ?thesis by simp
qed

lemma funext_ax_holds:
  assumes "Rep_tm ty = funext_ty"
  shows "0 \<in> elts (sem base_model \<sigma> \<rho> ty)"
  using funext_holds[of base_model \<sigma> \<rho>] assms
  by (simp add: sem_rep base_vals_def base_model_def)

section \<open>The connectives, as implemented\<close>

lemma sortV_zero: "sortV 0 = Props"
  by (simp add: sortV_def)

text \<open>\<open>False\<close> as \<open>\<forall>p : Prop, p\<close>, and \<open>True\<close> as \<open>\<forall>p : Prop, p \<rightarrow> p\<close>\<close>
definition falseV :: V where
  "falseV = aPi Props (\<lambda>p. p)"

definition trueV :: V where
  "trueV = aPi Props (\<lambda>p. aPi p (\<lambda>_. p))"

lemma falseV_PRP: "PRP falseV False"
  unfolding falseV_def by (auto simp: PRP_def aPi_nonempty intro: aPi_Props_mem)

lemma trueV_PRP: "PRP trueV True"
proof -
  have "aPi Props (\<lambda>p. aPi p (\<lambda>_. p)) \<in> elts Props" by (intro aPi_Props_mem) simp
  moreover have "aPi Props (\<lambda>p. aPi p (\<lambda>_. p)) \<noteq> 0"
    unfolding aPi_nonempty[of Props] by (auto simp: aPi_const_nonempty)
  ultimately show ?thesis by (simp add: PRP_def trueV_def)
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

section \<open>The value of a definition with one universe parameter\<close>

definition defn_expr1 :: "senv \<Rightarrow> name \<Rightarrow> (name \<times> expr) option" where
  "defn_expr1 C c = (case s_defn C c of Some ([p], v, h) \<Rightarrow> Some (p, Rep_tm v) | _ \<Rightarrow> None)"

lemma defn_value1:
  assumes inv: "inv M C" and e: "defn_expr1 C c = Some (p, E)"
  shows "m_const M c [n] = interp M (\<lambda>_. n) E (\<lambda>_. 0) []"
proof -
  from e obtain v h where d: "s_defn C c = Some ([p], v, h)" and E: "E = Rep_tm v"
    by (auto simp: defn_expr1_def split: option.splits list.splits)
  from inv have "defs_ok M C" by (simp add: inv_def)
  from defs_okD2[OF this d, of "[level.Param p]" "\<lambda>_. n" "\<lambda>_. 0"]
  have "m_const M c [n] = sem M (\<lambda>q. evalL (\<lambda>_. n) (inst_params [p] [level.Param p] q)) (\<lambda>_. 0) v"
    by simp
  moreover have "(\<lambda>q. evalL (\<lambda>_. n) (inst_params [p] [level.Param p] q)) = (\<lambda>_. n)"
    by (rule HOL.ext) (simp add: inst_params_def)
  ultimately show ?thesis by (simp add: sem_rep E)
qed

section \<open>The operations of \<open>Nat\<close>\<close>

text \<open>
  What determines the operations and relations on numbers. The Lean side provides them as plain
  constants with theorems of these forms (\<open>lean/Ops.lean\<close>); so the ported constants are the
  operations of HOL.
\<close>

lemma nat_add_char:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. f n 0 = n" "\<And>n m. f n (Suc m) = Suc (f n m)"
  shows "f = (+)"
proof (intro HOL.ext)
  fix n m show "f n m = n + m" by (induction m) (simp_all add: assms)
qed

lemma nat_mul_char:
  fixes f g :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. g n 0 = 0" "\<And>n m. g n (Suc m) = f (g n m) n" "f = (+)"
  shows "g = (*)"
proof (intro HOL.ext)
  fix n m show "g n m = n * m" by (induction m) (simp_all add: assms)
qed

lemma nat_pred_char:
  fixes p :: "nat \<Rightarrow> nat"
  assumes "p 0 = 0" "\<And>n. p (Suc n) = n"
  shows "p = (\<lambda>n. n - 1)"
proof (intro HOL.ext)
  fix n show "p n = n - 1" by (cases n) (simp_all add: assms)
qed

lemma nat_sub_char:
  fixes s :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. s n 0 = n" "\<And>n m. s n (Suc m) = p (s n m)" "p = (\<lambda>n. n - 1)"
  shows "s = (-)"
proof (intro HOL.ext)
  fix n m show "s n m = n - m" by (induction m) (simp_all add: assms)
qed

lemma nat_le_char:
  fixes l :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes refl: "\<And>n. l n n" and step: "\<And>n m. l n m \<Longrightarrow> l n (Suc m)"
    and zero: "\<And>n. l n 0 \<Longrightarrow> n = 0" and succ: "\<And>n m. l n (Suc m) \<Longrightarrow> l n m \<or> n = Suc m"
  shows "l = (\<le>)"
proof (intro HOL.ext iffI)
  fix n m
  show "l n m \<Longrightarrow> n \<le> m"
  proof (induction m)
    case 0
    then show ?case using zero by simp
  next
    case (Suc m)
    from succ[OF Suc.prems] Suc.IH show ?case by auto
  qed
  show "n \<le> m \<Longrightarrow> l n m"
    by (induction m) (auto simp: le_Suc_eq intro: refl step)
qed

lemma nat_lt_char:
  fixes t :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<And>n m. t n m \<Longrightarrow> l (Suc n) m" "\<And>n m. l (Suc n) m \<Longrightarrow> t n m" "l = (\<le>)"
  shows "t = (<)"
proof (intro HOL.ext)
  fix n m show "t n m = (n < m)" using assms(1)[of n m] assms(2)[of n m] assms(3) by auto
qed

lemma nat_pow_char:
  fixes w :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. w n 0 = Suc 0" "\<And>n m. w n (Suc m) = g (w n m) n" "g = (*)"
  shows "w = (^)"
proof (intro HOL.ext)
  fix n m show "w n m = n ^ m" by (induction m) (simp_all add: assms)
qed

lemma nat_ble_char:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "f 0 0 = Suc 0" "\<And>m. f 0 (Suc m) = Suc 0" "\<And>n. f (Suc n) 0 = 0"
    "\<And>n m. f (Suc n) (Suc m) = f n m"
  shows "f = (\<lambda>n m. if n \<le> m then 1 else 0)"
proof (intro HOL.ext)
  fix n m show "f n m = (if n \<le> m then 1 else 0)"
    by (induction n arbitrary: m; case_tac m) (simp_all add: assms)
qed

lemma nat_beq_char:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "f 0 0 = Suc 0" "\<And>m. f 0 (Suc m) = 0" "\<And>n. f (Suc n) 0 = 0"
    "\<And>n m. f (Suc n) (Suc m) = f n m"
  shows "f = (\<lambda>n m. if n = m then 1 else 0)"
proof (intro HOL.ext)
  fix n m show "f n m = (if n = m then 1 else 0)"
    by (induction n arbitrary: m; case_tac m) (simp_all add: assms)
qed

text \<open>
  Division and remainder together: \<open>m * (n div m) + n mod m = n\<close>, \<open>n div 0 = 0\<close>, and the
  remainder is below a positive divisor (by the comparison \<open>ble\<close>, which is \<open>1\<close> for true).
\<close>
lemma nat_divmod_char:
  fixes f g a w b :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes z: "\<And>n. f n 0 = 0" and e: "\<And>n m. a (w m (f n m)) (g n m) = n"
    and l: "\<And>n m. b (Suc (g n (Suc m))) (Suc m) = Suc 0"
    and a: "a = (+)" and w: "w = (*)" and b: "b = (\<lambda>n m. if n \<le> m then 1 else 0)"
  shows "f = (div) \<and> g = (mod)"
proof -
  have e': "m * f n m + g n m = n" for n m using e[of m n] a w by simp
  have l': "g n m < m" if "0 < m" for n m
  proof -
    from that obtain k where m: "m = Suc k" by (cases m) auto
    from l[of n k] b have "Suc (g n (Suc k)) \<le> Suc k" by (simp split: if_splits)
    with m show ?thesis by simp
  qed
  have "f n m = n div m \<and> g n m = n mod m" for n m
  proof (cases "m = 0")
    case True
    with z e'[of m n] show ?thesis by simp
  next
    case False
    then have r: "g n m < m" using l' by simp
    have "n div m = f n m"
      using arg_cong[OF e'[of m n], of "\<lambda>x. x div m"] r False by simp
    moreover have "n mod m = g n m"
      using arg_cong[OF e'[of m n], of "\<lambda>x. x mod m"] r False by simp
    ultimately show ?thesis by simp
  qed
  then show ?thesis by (auto intro!: HOL.ext)
qed

lemma nat_div_char:
  fixes f g a w b :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. f n 0 = 0" "\<And>n m. a (w m (f n m)) (g n m) = n"
    "\<And>n m. b (Suc (g n (Suc m))) (Suc m) = Suc 0"
    "a = (+)" "w = (*)" "b = (\<lambda>n m. if n \<le> m then 1 else 0)"
  shows "f = (div)"
  using nat_divmod_char[OF assms] by simp

lemma nat_mod_char:
  fixes f g a w b :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. f n 0 = 0" "\<And>n m. a (w m (f n m)) (g n m) = n"
    "\<And>n m. b (Suc (g n (Suc m))) (Suc m) = Suc 0"
    "a = (+)" "w = (*)" "b = (\<lambda>n m. if n \<le> m then 1 else 0)"
  shows "g = (mod)"
  using nat_divmod_char[OF assms] by simp

unbundle bit_operations_syntax

text \<open>
  Bitwise operations, by their recursion on the halves of the arguments: the equations of
  \<open>ImplAux.NatOp\<close> (\<open>lean/Impl.lean\<close>), with the bit as a function of the two remainders, given
  by comparisons with one (\<open>beq\<close>).
\<close>
lemma nat_bitwise_char:
  fixes f h c :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes z: "\<And>m. f 0 m = h 0 m" and sz: "\<And>n. f (Suc n) 0 = h (Suc n) 0"
    and ss: "\<And>n m. f (Suc n) (Suc m) =
      f (Suc n div 2) (Suc m div 2) + f (Suc n div 2) (Suc m div 2) + c (Suc n mod 2) (Suc m mod 2)"
    and hss: "\<And>n m. h (Suc n) (Suc m) = c (Suc n mod 2) (Suc m mod 2) + 2 * h (Suc n div 2) (Suc m div 2)"
  shows "f = h"
proof (intro HOL.ext)
  fix n m show "f n m = h n m"
  proof (induction n arbitrary: m rule: less_induct)
    case (less n)
    show ?case
    proof (cases n)
      case 0 then show ?thesis by (simp add: z)
    next
      case (Suc n')
      show ?thesis
      proof (cases m)
        case 0 with Suc show ?thesis by (simp add: sz)
      next
        case (Suc m')
        have "Suc n' div 2 < n" using \<open>n = Suc n'\<close> by simp
        from less.IH[OF this] Suc \<open>n = Suc n'\<close> show ?thesis by (simp add: ss hss)
      qed
    qed
  qed
qed

lemma beq_mod2: "(if x mod 2 = Suc 0 then 1 else 0) = x mod (2::nat)"
  by (cases "even x") auto

lemma nat_and_char:
  fixes f a g b d r :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>m. f 0 m = 0" "\<And>n. f (Suc n) 0 = 0"
    "\<And>n m. f (Suc n) (Suc m) =
      a (a (f (d (Suc n) (Suc (Suc 0))) (d (Suc m) (Suc (Suc 0))))
           (f (d (Suc n) (Suc (Suc 0))) (d (Suc m) (Suc (Suc 0)))))
        (g (b (r (Suc n) (Suc (Suc 0))) (Suc 0)) (b (r (Suc m) (Suc (Suc 0))) (Suc 0)))"
    "a = (+)" "g = (*)" "b = (\<lambda>n m. if n = m then 1 else 0)" "d = (div)" "r = (mod)"
  shows "f = (\<lambda>n m. n AND m)"
  by (rule nat_bitwise_char[where c = "(*)"])
    (use assms in \<open>simp_all add: beq_mod2 numeral_2_eq_2[symmetric] and_nat_unfold[of "Suc _"]\<close>)

lemma nat_or_char:
  fixes f a g s b d r :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>m. f 0 m = m" "\<And>n. f (Suc n) 0 = Suc n"
    "\<And>n m. f (Suc n) (Suc m) =
      a (a (f (d (Suc n) (Suc (Suc 0))) (d (Suc m) (Suc (Suc 0))))
           (f (d (Suc n) (Suc (Suc 0))) (d (Suc m) (Suc (Suc 0)))))
        (s (a (b (r (Suc n) (Suc (Suc 0))) (Suc 0)) (b (r (Suc m) (Suc (Suc 0))) (Suc 0)))
           (g (b (r (Suc n) (Suc (Suc 0))) (Suc 0)) (b (r (Suc m) (Suc (Suc 0))) (Suc 0))))"
    "a = (+)" "g = (*)" "s = (-)" "b = (\<lambda>n m. if n = m then 1 else 0)" "d = (div)" "r = (mod)"
  shows "f = (\<lambda>n m. n OR m)"
proof (rule nat_bitwise_char[where c = "\<lambda>x y. x + y - x * y"])
  have bit: "max x y = x + y - x * y" if "x < 2" "y < (2::nat)" for x y
    using that by (cases x; cases y) auto
  show "(Suc n OR Suc m) = Suc n mod 2 + Suc m mod 2 - Suc n mod 2 * (Suc m mod 2) + 2 * (Suc n div 2 OR Suc m div 2)" for n m
    using bit[of "Suc n mod 2" "Suc m mod 2"] by (simp add: or_nat_unfold[of "Suc n"])
qed (use assms in \<open>simp_all add: beq_mod2 numeral_2_eq_2[symmetric]\<close>)

lemma nat_xor_char:
  fixes f a g s b d r :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>m. f 0 m = m" "\<And>n. f (Suc n) 0 = Suc n"
    "\<And>n m. f (Suc n) (Suc m) =
      a (a (f (d (Suc n) (Suc (Suc 0))) (d (Suc m) (Suc (Suc 0))))
           (f (d (Suc n) (Suc (Suc 0))) (d (Suc m) (Suc (Suc 0)))))
        (s (a (b (r (Suc n) (Suc (Suc 0))) (Suc 0)) (b (r (Suc m) (Suc (Suc 0))) (Suc 0)))
           (g (Suc (Suc 0)) (g (b (r (Suc n) (Suc (Suc 0))) (Suc 0)) (b (r (Suc m) (Suc (Suc 0))) (Suc 0)))))"
    "a = (+)" "g = (*)" "s = (-)" "b = (\<lambda>n m. if n = m then 1 else 0)" "d = (div)" "r = (mod)"
  shows "f = (\<lambda>n m. n XOR m)"
proof (rule nat_bitwise_char[where c = "\<lambda>x y. x + y - 2 * (x * y)"])
  have bit: "(x + y) mod 2 = x + y - 2 * (x * y)" if "x < 2" "y < (2::nat)" for x y
    using that by (cases x; cases y) auto
  show "(Suc n XOR Suc m) = Suc n mod 2 + Suc m mod 2 - 2 * (Suc n mod 2 * (Suc m mod 2)) + 2 * (Suc n div 2 XOR Suc m div 2)" for n m
    using bit[of "Suc n mod 2" "Suc m mod 2"] by (simp add: xor_nat_unfold[of "Suc n"])
qed (use assms in \<open>simp_all add: beq_mod2 numeral_2_eq_2[symmetric]\<close>)

lemma nat_shl_char:
  fixes f g :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. f n 0 = n" "\<And>n m. f n (Suc m) = f (g (Suc (Suc 0)) n) m" "g = (*)"
  shows "f = (\<lambda>n m. n * 2 ^ m)"
proof (intro HOL.ext)
  fix n m show "f n m = n * 2 ^ m"
    by (induction m arbitrary: n) (simp_all add: assms numeral_2_eq_2[symmetric] ac_simps)
qed

lemma nat_shr_char:
  fixes f d :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n. f n 0 = n" "\<And>n m. f n (Suc m) = d (f n m) (Suc (Suc 0))" "d = (div)"
  shows "f = (\<lambda>n m. n div 2 ^ m)"
proof (intro HOL.ext)
  fix n m show "f n m = n div 2 ^ m"
  proof (induction m)
    case (Suc m)
    have "n div 2 ^ m div 2 = n div 2 ^ Suc m" by (simp only: div_mult2_eq[symmetric] power_Suc2)
    with Suc show ?case by (simp add: assms numeral_2_eq_2[symmetric])
  qed (simp add: assms)
qed

text \<open>The greatest common divisor, by Euclid's step (\<open>ImplAux.NatOp.gcd_zero\<close>, \<open>gcd_succ\<close>).\<close>
lemma nat_gcd_char:
  fixes f g :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes z: "\<And>n. f 0 n = n" and s: "\<And>n m. f (Suc n) m = f (g m (Suc n)) (Suc n)" and g: "g = (mod)"
  shows "f = gcd"
proof (intro HOL.ext)
  fix n m show "f n m = gcd n m"
  proof (induction n arbitrary: m rule: less_induct)
    case (less n)
    show ?case
    proof (cases n)
      case 0 then show ?thesis by (simp add: z)
    next
      case (Suc k)
      have "m mod Suc k < n" using Suc by simp
      then have "f (m mod Suc k) (Suc k) = gcd (m mod Suc k) (Suc k)" by (rule less)
      moreover have "gcd (m mod Suc k) (Suc k) = gcd (Suc k) m"
        by (metis gcd.commute gcd_red_nat)
      ultimately show ?thesis using Suc by (simp add: s g)
    qed
  qed
qed

lemma nat_min_char:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n m. l n m \<Longrightarrow> f n m = n" "\<And>n m. l m n \<Longrightarrow> f n m = m" "l = (\<le>)"
  shows "f = min"
proof (intro HOL.ext)
  fix n m show "f n m = min n m"
    using assms(1)[of n m] assms(2)[of m n] assms(3) by (cases "n \<le> m") auto
qed

lemma nat_max_char:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "\<And>n m. l m n \<Longrightarrow> f n m = n" "\<And>n m. l n m \<Longrightarrow> f n m = m" "l = (\<le>)"
  shows "f = max"
proof (intro HOL.ext)
  fix n m show "f n m = max n m"
    using assms(1)[of m n] assms(2)[of n m] assms(3) by (cases "n \<le> m") auto
qed

text \<open>Divisibility is restated on the Lean side as \<open>\<exists>c. b = a * c\<close>.\<close>
lemma nat_dvd_fold [lean_ops]: "(\<exists>c. b = a * c) = (a dvd b)" for a b :: nat
  by (simp add: dvd_def)

section \<open>Choice\<close>

text \<open>
  \<open>Classical.choice : {\<alpha> : Sort u} \<rightarrow> Nonempty \<alpha> \<rightarrow> \<alpha>\<close> is an axiom of Lean that is data, not
  a proposition, so it needs a value in the model. \<open>Nonempty \<alpha>\<close> is implemented as
  \<open>\<forall>P : Prop, (\<alpha> \<rightarrow> P) \<rightarrow> P\<close> (\<open>lean/ImplGen.lean\<close>), which has an element in the model only if
  \<open>\<alpha>\<close> has one; the value picks an element with the choice of HOL. The definition of
  \<open>Nonempty\<close> and the statement of the axiom, as Lean exports them, with the universe parameter:
\<close>
definition nonempty_body :: "name \<Rightarrow> expr" where
  "nonempty_body p =
     Lam (Sort (level.Param p)) (ForallE (Sort level.Zero) (ForallE (ForallE (BVar 1) (BVar 1)) (BVar 1)))"

definition choice_ty :: "name \<Rightarrow> expr" where
  "choice_ty q =
     ForallE (Sort (level.Param q))
       (ForallE (App (Const (Name STR ''Nonempty'') [level.Param q]) (BVar 0)) (BVar 1))"

definition nonemptyV :: "V \<Rightarrow> V" where
  "nonemptyV A = aPi Props (\<lambda>P. aPi (aPi A (\<lambda>_. P)) (\<lambda>_. P))"

definition choiceV :: "nat \<Rightarrow> V" where
  "choiceV n = alam (sortV n) (\<lambda>A. alam (nonemptyV A) (\<lambda>_. SOME x. x \<in> elts A))"

lemma nonemptyV_elem: "h \<in> elts (nonemptyV A) \<Longrightarrow> A \<noteq> 0"
proof
  assume h: "h \<in> elts (nonemptyV A)" and A: "A = 0"
  have e: "aPi (aPi A (\<lambda>_. 0)) (\<lambda>_. 0) = 0"
    using A by (simp add: aPi_const_empty aPi_const_nonempty)
  have z: "0 \<in> elts Props" by (simp add: Props_def)
  have "\<not> (\<forall>P \<in> elts Props. aPi (aPi A (\<lambda>_. P)) (\<lambda>_. P) \<noteq> 0)"
  proof
    assume "\<forall>P \<in> elts Props. aPi (aPi A (\<lambda>_. P)) (\<lambda>_. P) \<noteq> 0"
    from bspec[OF this z] e show False by simp
  qed
  with aPi_nonempty[of Props "\<lambda>P. aPi (aPi A (\<lambda>_. P)) (\<lambda>_. P)"]
  have "nonemptyV A = 0" unfolding nonemptyV_def by auto
  with h show False by simp
qed

lemma choiceV_mem: "choiceV n \<in> elts (aPi (sortV n) (\<lambda>A. aPi (nonemptyV A) (\<lambda>_. A)))"
  unfolding choiceV_def
proof (intro aPi_I)
  fix A h assume "h \<in> elts (nonemptyV A)"
  from nonemptyV_elem[OF this] have "\<exists>x. x \<in> elts A"
    using elts_eq_empty_iff by blast
  then show "(SOME x. x \<in> elts A) \<in> elts A" by (rule someI_ex)
qed

text \<open>For \<open>simp\<close>: \<open>aPi_cong\<close> keeps the domain as it is, this one rewrites it too.\<close>
lemma aPi_cong_dom: "A = A' \<Longrightarrow> (\<And>a. a \<in> elts A' \<Longrightarrow> B a = B' a) \<Longrightarrow> aPi A B = aPi A' B'"
  using aPi_cong[of A' B B'] by simp

text \<open>The value lies in the type of the axiom, as \<open>inv_val\<close> asks.\<close>
lemma choice_val:
  assumes inv: "inv M C" and ne: "defn_expr1 C (Name STR ''Nonempty'') = Some (p, nonempty_body p)"
    and ty: "Rep_tm ty = choice_ty q" and len: "length us = length [q]"
  shows "(\<lambda>ns. choiceV (hd ns)) (map (evalL \<sigma>) us) \<in>
    elts (sem M (\<lambda>p. evalL \<sigma> (inst_params [q] us p)) \<rho> ty)"
proof -
  from len obtain l where us: "us = [l]" by (cases us) auto
  let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params [q] us p)"
  have n: "?\<sigma> q = evalL \<sigma> l" by (simp add: us inst_params_def)
  have ne_val: "m_const M (Name STR ''Nonempty'') [k] = alam (sortV k) nonemptyV" for k
    using defn_value1[OF inv ne, of k]
    by (simp add: nonempty_body_def nonemptyV_def[abs_def] sortV_zero)
  have "sem M ?\<sigma> \<rho> ty = aPi (sortV (evalL \<sigma> l)) (\<lambda>A. aPi (nonemptyV A) (\<lambda>_. A))"
    by (simp add: sem_rep ty choice_ty_def n ne_val cong: aPi_cong_dom)
  with choiceV_mem[of "evalL \<sigma> l"] show ?thesis by (simp add: us)
qed

text \<open>For the loader: the axiom as a declaration \<open>d\<close>, whose parts are established by evaluation.\<close>
theorem inv_choice:
  assumes inv: "inv M C" and ok: "ok_ax C d" and ps: "fst (snd d) = [q]"
    and ne: "defn_expr1 C (Name STR ''Nonempty'') = Some (p, nonempty_body p)"
    and ty: "Rep_tm (snd (snd d)) = choice_ty q"
  shows "inv (add_val M (fst d) (\<lambda>ns. choiceV (hd ns))) (ext_ax C d)"
proof -
  obtain c ps' t where d: "d = (c, ps', t)" by (cases d) auto
  from ps d have ps': "ps' = [q]" by simp
  from ty d have t: "Rep_tm t = choice_ty q" by simp
  have "inv (add_val M c (\<lambda>ns. choiceV (hd ns))) (ext_ax C (c, ps', t))"
    by (rule inv_val[OF inv ok[unfolded d]]) (use choice_val[OF inv ne t] ps' in simp)
  with d show ?thesis by simp
qed

ML_file \<open>lean_setup.ML\<close>

end

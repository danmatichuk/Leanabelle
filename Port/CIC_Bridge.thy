theory CIC_Bridge
  imports CIC_Port
begin

text \<open>
  From statements about the model to statements in HOL. A Lean type that has a HOL counterpart
  is described by an embedding of the HOL type into \<open>V\<close> whose range is the value of the Lean
  type. A value is then described by the HOL value that the embedding maps to it, and a
  proposition by the HOL proposition that holds exactly if it is inhabited. The rules below
  derive such descriptions along the structure of a value; they are meant for resolution, with
  the HOL side unknown.
\<close>

section \<open>Embeddings\<close>

definition tyemb :: "V \<Rightarrow> ('a \<Rightarrow> V) \<Rightarrow> bool" where
  "tyemb T e \<equiv> inj e \<and> range e = elts T"

lemma tyemb_mem: "tyemb T e \<Longrightarrow> e a \<in> elts T"
  by (auto simp: tyemb_def)

lemma tyemb_inv: "tyemb T e \<Longrightarrow> inv_into UNIV e (e a) = a"
  by (simp add: tyemb_def)

lemma tyemb_surj: "tyemb T e \<Longrightarrow> x \<in> elts T \<Longrightarrow> e (inv_into UNIV e x) = x"
  by (simp add: tyemb_def f_inv_into_f)

lemma tyemb_eq: "tyemb T e \<Longrightarrow> e a = e b \<longleftrightarrow> a = b"
  by (auto simp: tyemb_def inj_def)

lemma tyemb_nat: "tyemb \<omega> ord_of_nat"
  by (auto simp: tyemb_def elts_\<omega> inj_def)

text \<open>The embedding of a function type.\<close>
definition efun :: "V \<Rightarrow> ('a \<Rightarrow> V) \<Rightarrow> ('b \<Rightarrow> V) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> V" where
  "efun A eA eB g = alam A (\<lambda>x. eB (g (inv_into UNIV eA x)))"

lemma efun_app: "tyemb A eA \<Longrightarrow> aapp (efun A eA eB g) (eA a) = eB (g a)"
  by (simp add: efun_def tyemb_mem tyemb_inv)

lemma tyemb_fun:
  assumes A: "tyemb A eA" and B: "tyemb B eB"
  shows "tyemb (aPi A (\<lambda>_. B)) (efun A eA eB)"
  unfolding tyemb_def
proof (intro conjI injI set_eqI iffI)
  fix g g' :: "'a \<Rightarrow> 'b"
  assume eq: "efun A eA eB g = efun A eA eB g'"
  show "g = g'"
  proof
    fix a
    from eq have "aapp (efun A eA eB g) (eA a) = aapp (efun A eA eB g') (eA a)" by simp
    then show "g a = g' a" by (simp add: efun_app[OF A] tyemb_eq[OF B])
  qed
next
  fix f assume "f \<in> range (efun A eA eB)"
  then show "f \<in> elts (aPi A (\<lambda>_. B))"
    by (auto simp: efun_def intro!: aPi_I tyemb_mem[OF B])
next
  fix f assume "f \<in> elts (aPi A (\<lambda>_. B))"
  then obtain F where f: "f = alam A F" and F: "\<And>x. x \<in> elts A \<Longrightarrow> F x \<in> elts B"
    by (auto simp: elts_aPi)
  have "efun A eA eB (\<lambda>a. inv_into UNIV eB (F (eA a))) = alam A F"
    unfolding efun_def
    by (rule alam_cong) (simp add: tyemb_surj[OF A] tyemb_surj[OF B] F)
  with f show "f \<in> range (efun A eA eB)" by (metis rangeI)
qed

section \<open>Descriptions of values and of propositions\<close>

definition EMB :: "V \<Rightarrow> V \<Rightarrow> ('a \<Rightarrow> V) \<Rightarrow> 'a \<Rightarrow> bool" where
  "EMB v T e a \<equiv> tyemb T e \<and> v = e a"

definition PRP :: "V \<Rightarrow> bool \<Rightarrow> bool" where
  "PRP P Q \<equiv> P \<in> elts Props \<and> (P \<noteq> 0) = Q"

lemma PRP_D: "v \<in> elts P \<Longrightarrow> PRP P Q \<Longrightarrow> Q"
  by (auto simp: PRP_def)

lemma EMB_app:
  assumes "EMB f (aPi A (\<lambda>_. B)) (efun A eA eB) g" "EMB x A eA a" "tyemb B eB"
  shows "EMB (aapp f x) B eB (g a)"
  using assms by (simp add: EMB_def efun_app)

lemma EMB_lam:
  assumes A: "tyemb A eA" and b: "\<And>x a. EMB x A eA a \<Longrightarrow> EMB (F x) B eB (G a)"
  shows "EMB (alam A F) (aPi A (\<lambda>_. B)) (efun A eA eB) G"
proof -
  have b': "tyemb B eB \<and> F (eA a) = eB (G a)" for a
    using b[of "eA a" a] A by (simp add: EMB_def)
  then have B: "tyemb B eB" by simp
  have "alam A F = efun A eA eB G"
    unfolding efun_def
  proof (rule alam_cong)
    fix x assume "x \<in> elts A"
    with b'[of "inv_into UNIV eA x"] show "F x = eB (G (inv_into UNIV eA x))" by (simp add: tyemb_surj[OF A])
  qed
  with tyemb_fun[OF A B] show ?thesis by (simp add: EMB_def)
qed

lemma EMB_zero: "EMB 0 \<omega> ord_of_nat 0"
  by (simp add: EMB_def tyemb_nat)

lemma EMB_succ: "EMB succV (aPi \<omega> (\<lambda>_. \<omega>)) (efun \<omega> ord_of_nat ord_of_nat) Suc"
proof -
  have "succV = efun \<omega> ord_of_nat ord_of_nat Suc"
    unfolding succV_def efun_def
    by (rule alam_cong) (auto elim!: omegaE simp: tyemb_inv[OF tyemb_nat])
  with tyemb_fun[OF tyemb_nat tyemb_nat] show ?thesis by (simp add: EMB_def)
qed

text \<open>\<open>Nat.rec\<close> with a motive that does not depend on the number.\<close>
lemma EMB_natrec:
  assumes B: "tyemb B eB" and Bs: "B \<in> elts (sortV u)"
    and z: "EMB z B eB z'"
    and s: "EMB s (aPi \<omega> (\<lambda>_. aPi B (\<lambda>_. B))) (efun \<omega> ord_of_nat (efun B eB eB)) s'"
    and t: "EMB t \<omega> ord_of_nat t'"
  shows "EMB (aapp (aapp (aapp (aapp (natrecV u) (alam \<omega> (\<lambda>_. B))) z) s) t) B eB (rec_nat z' s' t')"
proof -
  let ?mo = "alam \<omega> (\<lambda>_. B)"
  from z s t have z': "z = eB z'" and s': "s = efun \<omega> ord_of_nat (efun B eB eB) s'"
    and t': "t = ord_of_nat t'" by (simp_all add: EMB_def)
  have mo: "?mo \<in> elts (aPi \<omega> (\<lambda>_. sortV u))" by (intro aPi_I Bs)
  have zm: "z \<in> elts (aapp ?mo 0)"
    using ord_in_omega[of 0] by (simp add: z' tyemb_mem[OF B])
  have "s \<in> elts (aPi \<omega> (\<lambda>_. aPi B (\<lambda>_. B)))"
    unfolding s' by (rule tyemb_mem[OF tyemb_fun[OF tyemb_nat tyemb_fun[OF B B]]])
  also have "aPi \<omega> (\<lambda>_. aPi B (\<lambda>_. B)) = aPi \<omega> (\<lambda>n. aPi (aapp ?mo n) (\<lambda>_. aapp ?mo (aapp succV n)))"
    by (rule aPi_cong) (auto elim!: omegaE simp del: ord_of_nat.simps)
  finally have sm: "s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp ?mo n) (\<lambda>_. aapp ?mo (aapp succV n))))" .
  have "nrec z s (ord_of_nat n) = eB (rec_nat z' s' n)" for n
  proof (induction n)
    case 0
    show ?case by (simp add: z' del: ord_of_nat.simps)
  next
    case (Suc n)
    then show ?case
      by (simp add: s' efun_app[OF tyemb_nat] efun_app[OF B] del: ord_of_nat.simps)
  qed
  with natrecV_app[OF mo zm sm, of t] B show ?thesis by (simp add: t' EMB_def)
qed

lemma V_nonempty: "v \<noteq> 0 \<longleftrightarrow> (\<exists>x. x \<in> elts v)"
  by (metis elts_0 empty_iff V_equalityI)

lemma aPi_nonempty: "aPi A F \<noteq> 0 \<longleftrightarrow> (\<forall>x \<in> elts A. F x \<noteq> 0)"
proof
  assume "aPi A F \<noteq> 0"
  then obtain f where "f \<in> elts (aPi A F)" by (auto simp: V_nonempty)
  then have "\<And>x. x \<in> elts A \<Longrightarrow> aapp f x \<in> elts (F x)" by (rule aPi_D)
  then show "\<forall>x \<in> elts A. F x \<noteq> 0" by force
next
  assume "\<forall>x \<in> elts A. F x \<noteq> 0"
  then have "\<forall>x \<in> elts A. \<exists>y. y \<in> elts (F x)" by (simp add: V_nonempty)
  then obtain f where "\<forall>x \<in> elts A. f x \<in> elts (F x)" by metis
  then have "alam A f \<in> elts (aPi A F)" by (intro aPi_I) simp
  then show "aPi A F \<noteq> 0" by auto
qed

lemma PRP_all:
  assumes A: "tyemb A eA" and b: "\<And>x a. EMB x A eA a \<Longrightarrow> PRP (F x) (Q a)"
  shows "PRP (aPi A F) (\<forall>a. Q a)"
proof -
  have 1: "F (eA a) \<in> elts Props \<and> (F (eA a) \<noteq> 0) = Q a" for a
    using b[of "eA a" a] A by (simp add: EMB_def PRP_def)
  have el: "elts A = range eA" using A by (simp add: tyemb_def)
  then have "(\<forall>x \<in> elts A. F x \<noteq> 0) = (\<forall>a. F (eA a) \<noteq> 0)" by auto
  moreover have "aPi A F \<in> elts Props"
    by (rule aPi_Props_mem) (use 1 el in auto)
  ultimately show ?thesis using 1 by (simp add: PRP_def aPi_nonempty)
qed

lemma PRP_imp:
  assumes "PRP P p" "PRP Q q"
  shows "PRP (aPi P (\<lambda>_. Q)) (p \<longrightarrow> q)"
proof -
  have "(\<forall>x \<in> elts P. Q \<noteq> 0) = (P \<noteq> 0 \<longrightarrow> Q \<noteq> 0)" by (auto simp: V_nonempty[of P])
  moreover have "aPi P (\<lambda>_. Q) \<in> elts Props"
    by (rule aPi_Props_mem) (use assms in \<open>simp add: PRP_def\<close>)
  ultimately show ?thesis using assms by (simp add: PRP_def aPi_nonempty)
qed

lemma PRP_eq:
  assumes A: "tyemb A eA" and As: "A \<in> elts (sortV u)"
    and x: "EMB x A eA a" and y: "EMB y A eA b"
  shows "PRP (aapp (aapp (aapp (eqV u) A) x) y) (a = b)"
  using x y by (simp add: EMB_def PRP_def eqV_app[OF As] tyemb_mem[OF A] tyemb_eq[OF A])

text \<open>Propositions as values: \<open>Prop\<close> is described by \<open>bool\<close>.\<close>
definition ebool :: "bool \<Rightarrow> V" where
  "ebool b = (if b then 1 else 0)"

lemma tyemb_prop: "tyemb (sortV 0) ebool"
  by (auto simp: tyemb_def ebool_def inj_def sortV_def split: if_splits)

lemma PRP_emb: "EMB v (sortV 0) ebool b \<Longrightarrow> PRP v b"
  by (simp add: EMB_def PRP_def ebool_def sortV_def)

text \<open>An equation between propositions.\<close>
lemma PRP_eq_prop:
  assumes "PRP P p" "PRP Q q"
  shows "PRP (aapp (aapp (aapp (eqV (Suc 0)) (sortV 0)) P) Q) (p = q)"
proof -
  from assms have P: "P \<in> elts (sortV 0)" and Q: "Q \<in> elts (sortV 0)"
    and p: "p = (P \<noteq> 0)" and q: "q = (Q \<noteq> 0)" by (auto simp: PRP_def sortV_def)
  have "(P = Q) = ((P \<noteq> 0) = (Q \<noteq> 0))" using P Q by (auto simp: sortV_def Props_def)
  then show ?thesis
    using P Q by (simp add: PRP_def eqV_app[OF sortV_in_Suc] p q)
qed

lemma prop_sort: "sortV 0 \<in> elts (sortV (Suc 0))"
  by (rule sortV_in_Suc)

text \<open>The sorts of the types that have counterparts.\<close>
lemma omega_sort: "\<omega> \<in> elts (sortV (Suc 0))"
  by (simp add: sortV_def U_omega)

lemma fun_sort:
  "A \<in> elts (sortV (Suc n)) \<Longrightarrow> B \<in> elts (sortV (Suc n)) \<Longrightarrow> aPi A (\<lambda>_. B) \<in> elts (sortV (Suc n))"
  by (simp add: sortV_def U_Pi)

section \<open>Reading declarations off the environment\<close>

definition defn_expr :: "senv \<Rightarrow> name \<Rightarrow> expr option" where
  "defn_expr C c = (case s_defn C c of Some ([], v, h) \<Rightarrow> Some (Rep_tm v) | _ \<Rightarrow> None)"

definition const_expr :: "senv \<Rightarrow> name \<Rightarrow> expr option" where
  "const_expr C c = (case s_const C c of Some ([], ty) \<Rightarrow> Some (Rep_tm ty) | _ \<Rightarrow> None)"

lemma inv_defn_expr:
  assumes "inv M C" "defn_expr C c = Some e"
  shows "m_const M c [] = interp M \<sigma> e \<rho> []"
proof -
  from assms(2) obtain v h where "s_defn C c = Some ([], v, h)" "e = Rep_tm v"
    by (auto simp: defn_expr_def split: option.splits list.splits)
  with inv_defn[OF assms(1) this(1), of \<sigma> \<rho>] show ?thesis by (simp add: sem_rep)
qed

lemma inv_const_expr:
  assumes "inv M C" "const_expr C c = Some e" "c \<notin> base_names"
  shows "m_const M c [] \<in> elts (interp M \<sigma> e \<rho> [])"
proof -
  from assms(2) obtain ty where "s_const C c = Some ([], ty)" "e = Rep_tm ty"
    by (auto simp: const_expr_def split: option.splits list.splits)
  with inv_const[OF assms(1) this(1) assms(3), of \<sigma> \<rho>] show ?thesis by (simp add: sem_rep)
qed

lemma inv_base_consts:
  assumes "inv M C"
  shows "m_const M (Name STR ''Nat'') [] = \<omega>" "m_const M (Name STR ''Nat.zero'') [] = 0"
    "m_const M (Name STR ''Nat.succ'') [] = succV" "m_const M (Name STR ''Nat.rec'') [u] = natrecV u"
    "m_const M (Name STR ''Eq'') [u] = eqV u"
  using inv_base_vals[OF assms] by (simp_all add: base_vals_def)

lemmas inv_defn_expr0 = inv_defn_expr[where \<sigma> = "\<lambda>_. 0" and \<rho> = "\<lambda>_. 0"]
lemmas inv_const_expr0 = inv_const_expr[where \<sigma> = "\<lambda>_. 0" and \<rho> = "\<lambda>_. 0"]

lemma EMB_eqI: "w = v \<Longrightarrow> EMB v T e a \<Longrightarrow> EMB w T e a"
  by simp

lemma EMB_inv: "v \<in> elts T \<Longrightarrow> tyemb T e \<Longrightarrow> EMB v T e (inv_into UNIV e v)"
  by (simp add: EMB_def tyemb_surj)

lemma EMB_fold: "EMB v T e a \<Longrightarrow> b \<equiv> a \<Longrightarrow> EMB v T e b"
  by simp

section \<open>The procedure\<close>

text \<open>Descriptions of ported definitions; they are used for what is ported later.\<close>
named_theorems lean_emb

text \<open>
  Equations that say which HOL operation a ported constant is. A ported theorem is rewritten
  with them.
\<close>
named_theorems lean_ops

ML_file \<open>lean_port.ML\<close>

end

theory CIC_Model
  imports CIC_Base.CIC_SChk_Sound
begin

text \<open>
  An interpretation of the constants of an environment that consists of \<open>Nat\<close>, \<open>Eq\<close>, and
  definitions and theorems on top of them; and the proof that it satisfies the conditions of
  \<open>smodel\<close>.
\<close>

section \<open>The values of the constants of \<open>Nat\<close> and \<open>Eq\<close>\<close>

subsection \<open>Natural numbers\<close>

definition nat_of :: "V \<Rightarrow> nat" where
  "nat_of v = (THE n. ord_of_nat n = v)"

lemma nat_of_ord [simp]: "nat_of (ord_of_nat n) = n"
  by (simp add: nat_of_def)

lemma omegaE:
  assumes "v \<in> elts \<omega>" obtains n where "v = ord_of_nat n"
  using assms by (auto simp: elts_\<omega>)

lemma ord_in_omega [simp]: "ord_of_nat n \<in> elts \<omega>"
  by (auto simp: elts_\<omega>)

text \<open>\<open>Nat.succ\<close>\<close>
definition succV :: V where
  "succV = alam \<omega> succ"

lemma succV_app [simp]: "aapp succV (ord_of_nat n) = ord_of_nat (Suc n)"
  by (simp add: succV_def)

text \<open>Recursion on a natural number, with the step given as a set-theoretic function.\<close>
definition nrec :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "nrec z s t = rec_nat z (\<lambda>n r. aapp (aapp s (ord_of_nat n)) r) (nat_of t)"

lemma nrec_simps [simp]:
  "nrec z s (ord_of_nat 0) = z"
  "nrec z s (ord_of_nat (Suc n)) = aapp (aapp s (ord_of_nat n)) (nrec z s (ord_of_nat n))"
  by (simp_all add: nrec_def del: ord_of_nat.simps)

text \<open>The type of \<open>Nat.rec\<close> at level \<open>u\<close>, and its value.\<close>
definition natrecT :: "nat \<Rightarrow> V" where
  "natrecT u = aPi (aPi \<omega> (\<lambda>_. sortV u)) (\<lambda>mo.
     aPi (aapp mo 0) (\<lambda>z.
       aPi (aPi \<omega> (\<lambda>n. aPi (aapp mo n) (\<lambda>_. aapp mo (aapp succV n)))) (\<lambda>s.
         aPi \<omega> (\<lambda>t. aapp mo t))))"

definition natrecV :: "nat \<Rightarrow> V" where
  "natrecV u = alam (aPi \<omega> (\<lambda>_. sortV u)) (\<lambda>mo.
     alam (aapp mo 0) (\<lambda>z.
       alam (aPi \<omega> (\<lambda>n. aPi (aapp mo n) (\<lambda>_. aapp mo (aapp succV n)))) (\<lambda>s.
         alam \<omega> (\<lambda>t. nrec z s t))))"

lemma nrec_mem:
  assumes z: "z \<in> elts (aapp mo 0)"
    and s: "s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp mo n) (\<lambda>_. aapp mo (aapp succV n))))"
  shows "nrec z s (ord_of_nat n) \<in> elts (aapp mo (ord_of_nat n))"
proof (induction n)
  case 0
  from z show ?case by (simp del: ord_of_nat.simps) simp
next
  case (Suc n)
  from aPi_D[OF aPi_D[OF s ord_in_omega[of n]] Suc] show ?case
    by (simp del: ord_of_nat.simps)
qed

lemma natrecV_mem: "natrecV u \<in> elts (natrecT u)"
  unfolding natrecV_def natrecT_def
  by (intro aPi_I) (auto elim!: omegaE intro: nrec_mem)

lemma natrecV_app:
  assumes "mo \<in> elts (aPi \<omega> (\<lambda>_. sortV u))" "z \<in> elts (aapp mo 0)"
    "s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp mo n) (\<lambda>_. aapp mo (aapp succV n))))" "t \<in> elts \<omega>"
  shows "aapp (aapp (aapp (aapp (natrecV u) mo) z) s) t = nrec z s t"
  using assms by (simp add: natrecV_def)

subsection \<open>Equality\<close>

definition eqV :: "nat \<Rightarrow> V" where
  "eqV u = alam (sortV u) (\<lambda>A. alam A (\<lambda>a. alam A (\<lambda>b. if a = b then 1 else 0)))"

lemma eqV_app:
  "A \<in> elts (sortV u) \<Longrightarrow> a \<in> elts A \<Longrightarrow> b \<in> elts A \<Longrightarrow>
   aapp (aapp (aapp (eqV u) A) a) b = (if a = b then 1 else 0)"
  by (simp add: eqV_def)

definition eqT :: "nat \<Rightarrow> V" where
  "eqT u = aPi (sortV u) (\<lambda>A. aPi A (\<lambda>a. aPi A (\<lambda>b. sortV 0)))"

lemma eqV_mem: "eqV u \<in> elts (eqT u)"
  unfolding eqV_def eqT_def by (intro aPi_I) (simp add: sortV_def)

text \<open>\<open>Eq.refl\<close> is a proof, hence \<open>0\<close>.\<close>
definition eqreflT :: "nat \<Rightarrow> V" where
  "eqreflT u = aPi (sortV u) (\<lambda>A. aPi A (\<lambda>a. aapp (aapp (aapp (eqV u) A) a) a))"

lemma eqrefl_mem: "0 \<in> elts (eqreflT u)"
proof -
  have "alam (sortV u) (\<lambda>A. alam A (\<lambda>a. 0)) \<in> elts (eqreflT u)"
    unfolding eqreflT_def by (intro aPi_I) (simp add: eqV_app)
  then show ?thesis by simp
qed

text \<open>The type of \<open>Eq.rec\<close> at levels \<open>u\<close> (of the motive) and \<open>v\<close> (of the type), and its value.\<close>
definition eqrecT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "eqrecT u v = aPi (sortV v) (\<lambda>A. aPi A (\<lambda>a.
     aPi (aPi A (\<lambda>b. aPi (aapp (aapp (aapp (eqV v) A) a) b) (\<lambda>_. sortV u))) (\<lambda>mo.
       aPi (aapp (aapp mo a) (aapp (aapp 0 A) a)) (\<lambda>m.
         aPi A (\<lambda>b. aPi (aapp (aapp (aapp (eqV v) A) a) b) (\<lambda>t. aapp (aapp mo b) t))))))"

definition eqrecV :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "eqrecV u v = alam (sortV v) (\<lambda>A. alam A (\<lambda>a.
     alam (aPi A (\<lambda>b. aPi (aapp (aapp (aapp (eqV v) A) a) b) (\<lambda>_. sortV u))) (\<lambda>mo.
       alam (aapp (aapp mo a) (aapp (aapp 0 A) a)) (\<lambda>m.
         alam A (\<lambda>b. alam (aapp (aapp (aapp (eqV v) A) a) b) (\<lambda>t. m))))))"

lemma aapp_zero [simp]: "aapp 0 x = 0"
  by (rule V_equalityI) (simp add: elts_aapp)

lemma eqrecV_mem: "eqrecV u v \<in> elts (eqrecT u v)"
  unfolding eqrecV_def eqrecT_def
  by (intro aPi_I) (auto simp: eqV_app split: if_splits)

lemma eqrecV_app:
  assumes "A \<in> elts (sortV v)" "a \<in> elts A"
    "mo \<in> elts (aPi A (\<lambda>b. aPi (aapp (aapp (aapp (eqV v) A) a) b) (\<lambda>_. sortV u)))"
    "m \<in> elts (aapp (aapp mo a) (aapp (aapp 0 A) a))" "b \<in> elts A"
    "t \<in> elts (aapp (aapp (aapp (eqV v) A) a) b)"
  shows "aapp (aapp (aapp (aapp (aapp (aapp (eqrecV u v) A) a) mo) m) b) t = m"
  using assms by (simp add: eqrecV_def)

section \<open>The declarations of \<open>Nat\<close> and \<open>Eq\<close> as Lean exports them\<close>

definition nat_ty :: expr where
  "nat_ty = Sort (level.Succ level.Zero)"

definition zero_ty :: expr where
  "zero_ty = Const (Name STR ''Nat'') []"

definition succ_ty :: expr where
  "succ_ty = ForallE (Const (Name STR ''Nat'') []) (Const (Name STR ''Nat'') [])"

definition natrec_ty :: expr where
  "natrec_ty =
     ForallE (ForallE (Const (Name STR ''Nat'') []) (Sort (level.Param (Name STR ''u''))))
       (ForallE (App (BVar 0) (Const (Name STR ''Nat.zero'') []))
         (ForallE
           (ForallE (Const (Name STR ''Nat'') [])
             (ForallE (App (BVar 2) (BVar 0))
               (App (BVar 3) (App (Const (Name STR ''Nat.succ'') []) (BVar 1)))))
           (ForallE (Const (Name STR ''Nat'') []) (App (BVar 3) (BVar 0)))))"

definition eq_ty :: expr where
  "eq_ty = ForallE (Sort (level.Param (Name STR ''u_1''))) (ForallE (BVar 0) (ForallE (BVar 1) (Sort level.Zero)))"

definition eqrefl_ty :: expr where
  "eqrefl_ty =
     ForallE (Sort (level.Param (Name STR ''u_1'')))
       (ForallE (BVar 0)
         (App (App (App (Const (Name STR ''Eq'') [level.Param (Name STR ''u_1'')]) (BVar 1)) (BVar 0)) (BVar 0)))"

definition eqrec_ty :: expr where
  "eqrec_ty =
     ForallE (Sort (level.Param (Name STR ''u_1'')))
       (ForallE (BVar 0)
         (ForallE
           (ForallE (BVar 1)
             (ForallE
               (App (App (App (Const (Name STR ''Eq'') [level.Param (Name STR ''u_1'')]) (BVar 2)) (BVar 1)) (BVar 0))
               (Sort (level.Param (Name STR ''u'')))))
           (ForallE
             (App (App (BVar 0) (BVar 1))
               (App (App (Const (Name STR ''Eq.refl'') [level.Param (Name STR ''u_1'')]) (BVar 2)) (BVar 1)))
             (ForallE (BVar 3)
               (ForallE
                 (App (App (App (Const (Name STR ''Eq'') [level.Param (Name STR ''u_1'')]) (BVar 4)) (BVar 3)) (BVar 0))
                 (App (App (BVar 3) (BVar 1)) (BVar 0)))))))"

definition base_names :: "name set" where
  "base_names = {(Name STR ''Nat''), (Name STR ''Nat.zero''), (Name STR ''Nat.succ''), (Name STR ''Nat.rec''), (Name STR ''Eq''), (Name STR ''Eq.refl''), (Name STR ''Eq.rec'')}"

text \<open>The constant has these universe parameters and this type.\<close>
definition has_type :: "senv \<Rightarrow> name \<Rightarrow> name list \<Rightarrow> expr \<Rightarrow> bool" where
  "has_type C c ps e \<equiv> \<exists>\<tau>. s_const C c = Some (ps, \<tau>) \<and> Rep_tm \<tau> = e"

text \<open>
  The environment declares \<open>Nat\<close> and \<open>Eq\<close> as expected and does not unfold any of their
  constants.
\<close>
definition base_env :: "senv \<Rightarrow> bool" where
  "base_env C \<equiv>
     has_type C (Name STR ''Nat'') [] nat_ty \<and> has_type C (Name STR ''Nat.zero'') [] zero_ty \<and>
     has_type C (Name STR ''Nat.succ'') [] succ_ty \<and> has_type C (Name STR ''Nat.rec'') [(Name STR ''u'')] natrec_ty \<and>
     has_type C (Name STR ''Eq'') [(Name STR ''u_1'')] eq_ty \<and> has_type C (Name STR ''Eq.refl'') [(Name STR ''u_1'')] eqrefl_ty \<and>
     has_type C (Name STR ''Eq.rec'') [(Name STR ''u''), (Name STR ''u_1'')] eqrec_ty \<and>
     (\<forall>c \<in> base_names. s_defn C c = None)"

text \<open>The model gives the constants of \<open>Nat\<close> and \<open>Eq\<close> the values above.\<close>
definition base_vals :: "model \<Rightarrow> bool" where
  "base_vals M \<equiv>
     m_const M (Name STR ''Nat'') [] = \<omega> \<and> m_const M (Name STR ''Nat.zero'') [] = 0 \<and>
     m_const M (Name STR ''Nat.succ'') [] = succV \<and> (\<forall>u. m_const M (Name STR ''Nat.rec'') [u] = natrecV u) \<and>
     (\<forall>u. m_const M (Name STR ''Eq'') [u] = eqV u) \<and> (\<forall>u. m_const M (Name STR ''Eq.refl'') [u] = 0) \<and>
     (\<forall>u v. m_const M (Name STR ''Eq.rec'') [u, v] = eqrecV u v) \<and>
     (\<forall>n. m_lit M (literal.Nat n) = ord_of_nat n)"

subsection \<open>The interpretation of the declared types\<close>

lemma sem_rep: "sem M \<sigma> \<rho> \<tau> = interp M \<sigma> (Rep_tm \<tau>) \<rho> []"
  by (simp add: sem.rep_eq)

lemma interp_base_tys:
  assumes "base_vals M"
  shows "interp M \<sigma> nat_ty \<rho> [] = sortV (Suc 0)"
    and "interp M \<sigma> zero_ty \<rho> [] = \<omega>"
    and "interp M \<sigma> succ_ty \<rho> [] = aPi \<omega> (\<lambda>_. \<omega>)"
    and "interp M \<sigma> natrec_ty \<rho> [] = natrecT (\<sigma> (Name STR ''u''))"
    and "interp M \<sigma> eq_ty \<rho> [] = eqT (\<sigma> (Name STR ''u_1''))"
    and "interp M \<sigma> eqrefl_ty \<rho> [] = eqreflT (\<sigma> (Name STR ''u_1''))"
    and "interp M \<sigma> eqrec_ty \<rho> [] = eqrecT (\<sigma> (Name STR ''u'')) (\<sigma> (Name STR ''u_1''))"
  using assms
  by (simp_all add: base_vals_def nat_ty_def zero_ty_def succ_ty_def natrec_ty_def eq_ty_def
      eqrefl_ty_def eqrec_ty_def natrecT_def eqT_def eqreflT_def eqrecT_def)

lemma succV_mem: "succV \<in> elts (aPi \<omega> (\<lambda>_. \<omega>))"
  unfolding succV_def by (intro aPi_I) (auto elim!: omegaE simp flip: ord_of_nat.simps(2))

lemma inst_params_simps [simp]:
  "inst_params [p] [u] p = u"
  "p \<noteq> q \<Longrightarrow> inst_params [p, q] [u, v] p = u"
  "p \<noteq> q \<Longrightarrow> inst_params [p, q] [u, v] q = v"
  by (simp_all add: inst_params_def)

text \<open>The constants of \<open>Nat\<close> and \<open>Eq\<close> lie in their types.\<close>
lemma base_const_mem:
  assumes bv: "base_vals M" and be: "base_env C"
    and c: "s_const C c = Some (ps, \<tau>)" and b: "c \<in> base_names" and len: "length us = length ps"
  shows "m_const M c (map (evalL \<sigma>) us) \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> \<tau>)"
proof -
  note tys = interp_base_tys[OF bv]
  from b have "c = (Name STR ''Nat'') \<or> c = (Name STR ''Nat.zero'') \<or> c = (Name STR ''Nat.succ'') \<or> c = (Name STR ''Nat.rec'') \<or>
      c = (Name STR ''Eq'') \<or> c = (Name STR ''Eq.refl'') \<or> c = (Name STR ''Eq.rec'')"
    by (simp only: base_names_def insert_iff empty_iff simp_thms)
  then show ?thesis
  proof (elim disjE)
    assume 1: "c = (Name STR ''Nat'')"
    with be c have "ps = []" "Rep_tm \<tau> = nat_ty" by (auto simp: base_env_def has_type_def)
    with len bv 1 show ?thesis
      by (simp add: sem_rep tys base_vals_def sortV_def U_omega)
  next
    assume 2: "c = (Name STR ''Nat.zero'')"
    with be c have "ps = []" "Rep_tm \<tau> = zero_ty" by (auto simp: base_env_def has_type_def)
    with len bv 2 ord_in_omega[of 0] show ?thesis
      by (simp add: sem_rep tys base_vals_def)
  next
    assume 3: "c = (Name STR ''Nat.succ'')"
    with be c have "ps = []" "Rep_tm \<tau> = succ_ty" by (auto simp: base_env_def has_type_def)
    with len bv 3 show ?thesis
      by (simp add: sem_rep tys base_vals_def succV_mem)
  next
    assume 4: "c = (Name STR ''Nat.rec'')"
    with be c have ps: "ps = [(Name STR ''u'')]" and \<tau>: "Rep_tm \<tau> = natrec_ty"
      by (auto simp: base_env_def has_type_def)
    from len ps obtain u where "us = [u]" by (cases us) auto
    with ps \<tau> bv 4 show ?thesis
      by (simp add: sem_rep tys base_vals_def natrecV_mem)
  next
    assume 5: "c = (Name STR ''Eq'')"
    with be c have ps: "ps = [(Name STR ''u_1'')]" and \<tau>: "Rep_tm \<tau> = eq_ty"
      by (auto simp: base_env_def has_type_def)
    from len ps obtain u where "us = [u]" by (cases us) auto
    with ps \<tau> bv 5 show ?thesis
      by (simp add: sem_rep tys base_vals_def eqV_mem)
  next
    assume 6: "c = (Name STR ''Eq.refl'')"
    with be c have ps: "ps = [(Name STR ''u_1'')]" and \<tau>: "Rep_tm \<tau> = eqrefl_ty"
      by (auto simp: base_env_def has_type_def)
    from len ps obtain u where "us = [u]" by (cases us) auto
    with ps \<tau> bv 6 show ?thesis
      by (simp add: sem_rep tys base_vals_def eqrefl_mem)
  next
    assume 7: "c = (Name STR ''Eq.rec'')"
    with be c have ps: "ps = [(Name STR ''u''), (Name STR ''u_1'')]" and \<tau>: "Rep_tm \<tau> = eqrec_ty"
      by (auto simp: base_env_def has_type_def)
    from len ps obtain u v where "us = [u, v]"
      by (cases us; cases "tl us") auto
    with ps \<tau> bv 7 show ?thesis
      by (simp add: sem_rep tys base_vals_def eqrecV_mem)
  qed
qed

section \<open>Typed argument lists, read off the declared type\<close>

text \<open>The number of leading binders of a type.\<close>
fun arity :: "expr \<Rightarrow> nat" where
  "arity (ForallE A B) = Suc (arity B)"
| "arity _ = 0"

text \<open>
  As \<open>sem_spine\<close>, but on values and without instantiating the type: the values are pushed on
  the list of bound variables instead.
\<close>
fun rspine :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> expr \<Rightarrow> V list \<Rightarrow> V list \<Rightarrow> bool" where
  "rspine M \<sigma> \<rho> e stk [] = True"
| "rspine M \<sigma> \<rho> e stk (v # vs) = (case e of
      ForallE A B \<Rightarrow> v \<in> elts (interp M \<sigma> A \<rho> stk) \<and> rspine M \<sigma> \<rho> B (v # stk) vs
    | _ \<Rightarrow> False)"

lemma arity_instB: "arity e \<le> arity (instB as k e)"
  by (induction e arbitrary: k) auto

lemma arity_instLE [simp]: "arity (instLE ps us e) = arity e"
  by (induction e) auto

lemma rspine_instB:
  assumes a: "lcAt 0 a"
  shows "length vs \<le> arity e \<Longrightarrow> k \<le> length stk \<Longrightarrow>
    rspine M \<sigma> \<rho> (instB [a] k e) stk vs =
    rspine M \<sigma> \<rho> e (take k stk @ interp M \<sigma> a \<rho> [] # drop k stk) vs"
proof (induction vs arbitrary: e k stk)
  case (Cons v vs)
  from Cons.prems(1) obtain A B where e: "e = ForallE A B" by (cases e) auto
  from Cons.IH[of B "Suc k" "v # stk"] Cons.prems e interp_instB[OF a Cons.prems(2), of M \<sigma> A \<rho>]
  show ?case by simp
qed simp

lemma rspine_instLE:
  "rspine M \<sigma> \<rho> (instLE ps us e) stk vs =
   rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> e stk vs"
proof (induction vs arbitrary: e stk)
  case (Cons v vs)
  then show ?case by (cases e) (simp_all add: interp_instLE)
qed simp

lemma sem_spine_rspine:
  "sem_spine M \<sigma> \<rho> T as \<Longrightarrow> length as \<le> arity (Rep_tm T) \<Longrightarrow>
   rspine M \<sigma> \<rho> (Rep_tm T) [] (map (sem M \<sigma> \<rho>) as)"
proof (induction as arbitrary: T)
  case (Cons a as)
  from Cons.prems(1) obtain A B where T: "tview T = VPi A B"
    and a: "sem M \<sigma> \<rho> a \<in> elts (sem M \<sigma> \<rho> A)" and rest: "sem_spine M \<sigma> \<rho> (bopen B a) as"
    by (auto split: view.splits)
  from tview_eqs(6)[OF T] have rep: "Rep_tm T = ForallE (Rep_tm A) (Rep_body B)"
    by (simp add: tPi.rep_eq)
  have lc: "lcAt 0 (Rep_tm a)" using Rep_tm[of a] by simp
  have "length as \<le> arity (Rep_tm (bopen B a))"
    using Cons.prems(2) rep arity_instB[of "Rep_body B" "[Rep_tm a]" 0]
    by (simp add: bopen.rep_eq inst0_def)
  from Cons.IH[OF rest this] rspine_instB[OF lc, of "map (sem M \<sigma> \<rho>) as" "Rep_body B" 0 "[]" M \<sigma> \<rho>]
    Cons.prems(2) rep
  have "rspine M \<sigma> \<rho> (Rep_body B) [sem M \<sigma> \<rho> a] (map (sem M \<sigma> \<rho>) as)"
    by (simp add: bopen.rep_eq inst0_def sem_rep[of M \<sigma> \<rho> a, symmetric])
  with a rep show ?case by (simp add: sem_rep[of M \<sigma> \<rho> A, symmetric])
qed simp

section \<open>The recursors compute\<close>

lemma nrec_0 [simp]: "nrec z s 0 = z"
  using nrec_simps(1)[of z s] by simp

context
  fixes M :: model and C :: senv
  assumes bv: "base_vals M" and be: "base_env C"
begin

lemma natrec_spine:
  assumes ct: "s_const C (Name STR ''Nat.rec'') = Some (ps, cty)" and len: "length us = length ps"
    and sp: "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, t]"
  obtains u where "us = [u]"
    and "sem M \<sigma> \<rho> mo \<in> elts (aPi \<omega> (\<lambda>_. sortV (evalL \<sigma> u)))"
    and "sem M \<sigma> \<rho> z \<in> elts (aapp (sem M \<sigma> \<rho> mo) 0)"
    and "sem M \<sigma> \<rho> s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp (sem M \<sigma> \<rho> mo) n)
            (\<lambda>_. aapp (sem M \<sigma> \<rho> mo) (aapp succV n))))"
    and "sem M \<sigma> \<rho> t \<in> elts \<omega>"
proof -
  from be ct have ps: "ps = [(Name STR ''u'')]" and rep: "Rep_tm cty = natrec_ty"
    by (auto simp: base_env_def has_type_def)
  from len ps obtain u where us: "us = [u]" by (cases us) auto
  have "length [mo, z, s, t] \<le> arity (Rep_tm (tInstL ps us cty))"
    by (simp add: tInstL.rep_eq rep natrec_ty_def)
  from sem_spine_rspine[OF sp this]
  have "rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> natrec_ty []
          (map (sem M \<sigma> \<rho>) [mo, z, s, t])"
    by (simp only: tInstL.rep_eq rep rspine_instLE)
  with bv ps us show ?thesis
    by (intro that[of u]) (simp_all add: natrec_ty_def base_vals_def)
qed

lemma natrec_zero:
  assumes ct: "s_const C (Name STR ''Nat.rec'') = Some (ps, cty)" and len: "length us = length ps"
    and sp: "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tConst (Name STR ''Nat.zero'') []]"
  shows "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, tConst (Name STR ''Nat.zero'') []]) = sem M \<sigma> \<rho> z"
proof -
  from natrec_spine[OF ct len sp] obtain u where us: "us = [u]"
    and m: "sem M \<sigma> \<rho> mo \<in> elts (aPi \<omega> (\<lambda>_. sortV (evalL \<sigma> u)))"
      "sem M \<sigma> \<rho> z \<in> elts (aapp (sem M \<sigma> \<rho> mo) 0)"
      "sem M \<sigma> \<rho> s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp (sem M \<sigma> \<rho> mo) n)
            (\<lambda>_. aapp (sem M \<sigma> \<rho> mo) (aapp succV n))))"
    by metis
  from natrecV_app[OF m ord_in_omega[of 0]] bv us show ?thesis
    by (simp add: sem_tApps base_vals_def)
qed

lemma natrec_succ:
  assumes ct: "s_const C (Name STR ''Nat.rec'') = Some (ps, cty)" and len: "length us = length ps"
    and sp: "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) pn]"
    and pn: "sem M \<sigma> \<rho> pn \<in> elts (sem M \<sigma> \<rho> (tConst (Name STR ''Nat'') []))"
  shows "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) pn]) =
     sem M \<sigma> \<rho> (tApps s [pn, tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, pn]])"
proof -
  from natrec_spine[OF ct len sp] obtain u where us: "us = [u]"
    and m: "sem M \<sigma> \<rho> mo \<in> elts (aPi \<omega> (\<lambda>_. sortV (evalL \<sigma> u)))"
      "sem M \<sigma> \<rho> z \<in> elts (aapp (sem M \<sigma> \<rho> mo) 0)"
      "sem M \<sigma> \<rho> s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp (sem M \<sigma> \<rho> mo) n)
            (\<lambda>_. aapp (sem M \<sigma> \<rho> mo) (aapp succV n))))"
    by metis
  from pn bv obtain j where j: "sem M \<sigma> \<rho> pn = ord_of_nat j"
    by (auto simp: base_vals_def elim: omegaE)
  from natrecV_app[OF m ord_in_omega[of "Suc j"]] natrecV_app[OF m ord_in_omega[of j]] bv us j
  show ?thesis
    by (simp add: sem_tApps base_vals_def del: ord_of_nat.simps)
qed

lemma eqrec_app:
  assumes ct: "s_const C (Name STR ''Eq.rec'') = Some (ps, cty)" and len: "length us = length ps"
    and six: "length as = 6" and sp: "sem_spine M \<sigma> \<rho> (tInstL ps us cty) as"
  shows "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Eq.rec'') us) as) = sem M \<sigma> \<rho> (as ! 3)"
proof -
  from be ct have ps: "ps = [(Name STR ''u''), (Name STR ''u_1'')]" and rep: "Rep_tm cty = eqrec_ty"
    by (auto simp: base_env_def has_type_def)
  from len ps obtain u v where us: "us = [u, v]" by (cases us; cases "tl us") auto
  from six obtain A a mo m b t where as: "as = [A, a, mo, m, b, t]"
    by (auto simp: length_Suc_conv numeral_eq_Suc)
  have "length as \<le> arity (Rep_tm (tInstL ps us cty))"
    by (simp add: tInstL.rep_eq rep eqrec_ty_def six)
  from sem_spine_rspine[OF sp this]
  have "rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> eqrec_ty [] (map (sem M \<sigma> \<rho>) as)"
    by (simp only: tInstL.rep_eq rep rspine_instLE)
  with bv ps us as have
    "sem M \<sigma> \<rho> A \<in> elts (sortV (evalL \<sigma> v))" "sem M \<sigma> \<rho> a \<in> elts (sem M \<sigma> \<rho> A)"
    "sem M \<sigma> \<rho> mo \<in> elts (aPi (sem M \<sigma> \<rho> A) (\<lambda>b. aPi (aapp (aapp (aapp (eqV (evalL \<sigma> v))
        (sem M \<sigma> \<rho> A)) (sem M \<sigma> \<rho> a)) b) (\<lambda>_. sortV (evalL \<sigma> u))))"
    "sem M \<sigma> \<rho> m \<in> elts (aapp (aapp (sem M \<sigma> \<rho> mo) (sem M \<sigma> \<rho> a))
        (aapp (aapp 0 (sem M \<sigma> \<rho> A)) (sem M \<sigma> \<rho> a)))"
    "sem M \<sigma> \<rho> b \<in> elts (sem M \<sigma> \<rho> A)"
    "sem M \<sigma> \<rho> t \<in> elts (aapp (aapp (aapp (eqV (evalL \<sigma> v)) (sem M \<sigma> \<rho> A)) (sem M \<sigma> \<rho> a))
        (sem M \<sigma> \<rho> b))"
    by (simp_all add: eqrec_ty_def base_vals_def)
  from eqrecV_app[OF this] bv us as show ?thesis
    by (simp add: sem_tApps base_vals_def)
qed

end

section \<open>The conditions of \<open>smodel\<close>\<close>

text \<open>The remaining constants lie in their types, and definitions equal their values.\<close>
definition defs_ok :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "defs_ok M C \<equiv>
     (\<forall>c ps \<tau> us \<sigma> \<rho>. s_const C c = Some (ps, \<tau>) \<longrightarrow> c \<notin> base_names \<longrightarrow> length us = length ps \<longrightarrow>
        m_const M c (map (evalL \<sigma>) us) \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> \<tau>)) \<and>
     (\<forall>c ps v h us \<sigma> \<rho>. s_defn C c = Some (ps, v, h) \<longrightarrow> length us = length ps \<longrightarrow>
        m_const M c (map (evalL \<sigma>) us) = sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> v)"

text \<open>The conditions on projections.\<close>
definition projs_ok :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "projs_ok M C \<equiv>
     (\<forall>S ctor np nf ps cty us as i T s \<tau> \<sigma> \<rho>.
        s_struct C S = Some (ctor, np, nf) \<longrightarrow> s_const C ctor = Some (ps, cty) \<longrightarrow>
        length us = length ps \<longrightarrow> length as = np \<longrightarrow> i < nf \<longrightarrow>
        tforalls as (tInstL ps us cty) = Some T \<longrightarrow> tproj_type S s 0 i T = Some \<tau> \<longrightarrow>
        sem M \<sigma> \<rho> s \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as)) \<longrightarrow>
        m_proj M S i (sem M \<sigma> \<rho> s) \<in> elts (sem M \<sigma> \<rho> \<tau>)) \<and>
     (\<forall>S ctor np nf ps cty us as i \<sigma> \<rho>.
        s_struct C S = Some (ctor, np, nf) \<longrightarrow> s_const C ctor = Some (ps, cty) \<longrightarrow>
        length us = length ps \<longrightarrow> length as = np + nf \<longrightarrow> i < nf \<longrightarrow>
        sem_spine M \<sigma> \<rho> (tInstL ps us cty) as \<longrightarrow>
        m_proj M S i (sem M \<sigma> \<rho> (tApps (tConst ctor us) as)) = sem M \<sigma> \<rho> (as ! (np + i))) \<and>
     (\<forall>S ctor np nf ps cty us as us' as' v w \<sigma> \<rho>.
        s_struct C S = Some (ctor, np, nf) \<longrightarrow> s_const C ctor = Some (ps, cty) \<longrightarrow>
        length us = length ps \<longrightarrow> length as = np \<longrightarrow> length us' = length ps \<longrightarrow> length as' = np \<longrightarrow>
        v \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as)) \<longrightarrow>
        w \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us') as')) \<longrightarrow>
        (\<forall>i < nf. m_proj M S i v = m_proj M S i w) \<longrightarrow> v = w)"

text \<open>
  The constants that the environment takes for operations on natural numbers are declared, and
  are those operations on literals.
\<close>
definition natops_ok :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "natops_ok M C \<equiv>
     (\<forall>c opn. s_natop C c = Some (FOp opn) \<longrightarrow> s_const C c \<noteq> None \<and>
        (\<forall>m n. aapp (aapp (m_const M c []) (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
           m_lit M (literal.Nat (nat_op opn m n))))"

text \<open>What is recorded for definitions with their bodies.\<close>
definition lits_ok :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "lits_ok M C \<equiv>
     (\<forall>D xs As t. s_litdef C D = Some (xs, As, t) \<longrightarrow>
        distinct xs \<and> length As = length xs \<and>
        (\<forall>ps v h \<sigma> \<rho>. s_defn C D = Some (ps, v, h) \<longrightarrow>
           (\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M \<sigma> \<rho> (As ! j))) \<longrightarrow>
           foldl aapp (sem M \<sigma> \<rho> v) (map \<rho> xs) = sem M \<sigma> \<rho> t) \<and>
        (\<forall>\<sigma> \<rho> u. (\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M \<sigma> \<rho> (As ! j))) \<longrightarrow>
           u \<in> lit_reach C t \<longrightarrow> node_ok C M \<sigma> \<rho> u))"

lemma natops_ok_agree:
  assumes no: "natops_ok M C" and "s_natop C' = s_natop C" and "m_lit M' = m_lit M"
    and x: "\<And>x. s_const C x \<noteq> None \<Longrightarrow> m_const M' x = m_const M x \<and> s_const C' x \<noteq> None"
  shows "natops_ok M' C'"
  unfolding natops_ok_def
proof (intro allI impI)
  fix c opn assume "s_natop C' c = Some (FOp opn)"
  with assms(2) have "s_natop C c = Some (FOp opn)" by simp
  with no have dc: "s_const C c \<noteq> None"
    and op: "\<And>m n. aapp (aapp (m_const M c []) (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
      m_lit M (literal.Nat (nat_op opn m n))"
    unfolding natops_ok_def by blast+
  from x[OF dc] op assms(3)
  show "s_const C' c \<noteq> None \<and>
    (\<forall>m n. aapp (aapp (m_const M' c []) (m_lit M' (literal.Nat m))) (m_lit M' (literal.Nat n)) =
       m_lit M' (literal.Nat (nat_op opn m n)))"
    by simp
qed

theorem smodel_base:
  assumes bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and pr: "projs_ok M C"
    and no: "natops_ok M C" and lo: "lits_ok M C"
  shows "smodel M C"
proof
  fix w u A a b
  assume "w \<in> elts (aapp (aapp (aapp (m_const M (Name STR ''Eq'') [u]) A) a) b)"
  with bv have w: "w \<in> elts (aapp (aapp (aapp (eqV u) A) a) b)" by (simp add: base_vals_def)
  show "a = b"
  proof (rule ccontr)
    assume ne: "a \<noteq> b"
    have "aapp (aapp (aapp (eqV u) A) a) b = 0"
    proof (cases "A \<in> elts (sortV u) \<and> a \<in> elts A \<and> b \<in> elts A")
      case True
      with ne show ?thesis by (simp add: eqV_app)
    next
      case False
      have z: "aapp 0 x = 0" for x :: V by (rule V_equalityI) (auto simp: elts_aapp)
      from False show ?thesis
        by (cases "A \<in> elts (sortV u)"; cases "a \<in> elts A")
          (auto simp: eqV_def aapp_alam_out z)
    qed
    with w show False by simp
  qed
next
  fix c opn m n
  assume "s_natop C c = Some (FOp opn)"
  with no show "aapp (aapp (m_const M c []) (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
     m_lit M (literal.Nat (nat_op opn m n))"
    unfolding natops_ok_def by blast
next
  fix c ps \<tau> \<sigma> \<rho> and us :: "level list"
  assume "s_const C c = Some (ps, \<tau>)" "length us = length ps"
  with base_const_mem[OF bv be] d
  show "m_const M c (map (evalL \<sigma>) us) \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> \<tau>)"
    unfolding defs_ok_def by blast
next
  fix c ps v h \<sigma> \<rho> and us :: "level list"
  assume "s_defn C c = Some (ps, v, h)" "length us = length ps"
  with d show "m_const M c (map (evalL \<sigma>) us) = sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> v"
    unfolding defs_ok_def by blast
next
  fix n
  from bv show "m_lit M (literal.Nat n) \<in> elts (m_const M (Name STR ''Nat'') [])"
    by (simp add: base_vals_def)
next
  fix \<sigma> \<rho> n
  from bv show "sem M \<sigma> \<rho> (tLitUnfold (literal.Nat n)) = m_lit M (literal.Nat n)"
    by (cases n) (simp_all add: sem_rep tLitUnfold.rep_eq base_vals_def)
next
  fix ps cty us \<sigma> \<rho> mo z s
  assume "s_const C (Name STR ''Nat.rec'') = Some (ps, cty)" "length us = length ps"
    "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tConst (Name STR ''Nat.zero'') []]"
  from natrec_zero[OF bv be this]
  show "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, tConst (Name STR ''Nat.zero'') []]) = sem M \<sigma> \<rho> z" .
next
  fix ps cty us \<sigma> \<rho> mo z s pn
  assume "s_const C (Name STR ''Nat.rec'') = Some (ps, cty)" "length us = length ps"
    "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) pn]"
    "sem M \<sigma> \<rho> pn \<in> elts (sem M \<sigma> \<rho> (tConst (Name STR ''Nat'') []))"
  from natrec_succ[OF bv be this]
  show "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) pn]) =
     sem M \<sigma> \<rho> (tApps s [pn, tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, pn]])" .
next
  fix ps cty us as \<sigma> \<rho>
  assume "s_const C (Name STR ''Eq.rec'') = Some (ps, cty)" "length us = length ps" "length as = 6"
    "sem_spine M \<sigma> \<rho> (tInstL ps us cty) as"
  from eqrec_app[OF bv be this]
  show "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Eq.rec'') us) as) = sem M \<sigma> \<rho> (as ! 3)" .
next
  fix S ctor np nf ps cty as i T s \<tau> \<sigma> \<rho> and us :: "level list"
  assume a: "s_struct C S = Some (ctor, np, nf)" "s_const C ctor = Some (ps, cty)"
    "length us = length ps" "length as = np" "i < nf"
    "tforalls as (tInstL ps us cty) = Some T" "tproj_type S s 0 i T = Some \<tau>"
    "sem M \<sigma> \<rho> s \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))"
  from pr[unfolded projs_ok_def, THEN conjunct1, rule_format, OF a]
  show "m_proj M S i (sem M \<sigma> \<rho> s) \<in> elts (sem M \<sigma> \<rho> \<tau>)" .
next
  fix S ctor np nf ps cty as i \<sigma> \<rho> and us :: "level list"
  assume a: "s_struct C S = Some (ctor, np, nf)" "s_const C ctor = Some (ps, cty)"
    "length us = length ps" "length as = np + nf" "i < nf"
    "sem_spine M \<sigma> \<rho> (tInstL ps us cty) as"
  from pr[unfolded projs_ok_def, THEN conjunct2, THEN conjunct1, rule_format, OF a]
  show "m_proj M S i (sem M \<sigma> \<rho> (tApps (tConst ctor us) as)) = sem M \<sigma> \<rho> (as ! (np + i))" .
next
  fix S ctor np nf ps cty as as' v w \<sigma> \<rho> and us us' :: "level list"
  assume a: "s_struct C S = Some (ctor, np, nf)" "s_const C ctor = Some (ps, cty)"
    "length us = length ps" "length as = np" "length us' = length ps" "length as' = np"
    "v \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))"
    "w \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us') as'))"
    and p: "\<And>i. i < nf \<Longrightarrow> m_proj M S i v = m_proj M S i w"
  from pr[unfolded projs_ok_def, THEN conjunct2, THEN conjunct2, rule_format, OF a p]
  show "v = w" .
next
  fix D xs As t
  assume "s_litdef C D = Some (xs, As, t)"
  with lo show "distinct xs \<and> length As = length xs" unfolding lits_ok_def by blast
next
  fix D xs As t ps v h \<rho> \<sigma>
  assume a: "s_litdef C D = Some (xs, As, t)" "s_defn C D = Some (ps, v, h)"
    and r: "\<And>j. j < length xs \<Longrightarrow> \<rho> (xs ! j) \<in> elts (sem M \<sigma> \<rho> (As ! j))"
  from lo a r show "foldl aapp (sem M \<sigma> \<rho> v) (map \<rho> xs) = sem M \<sigma> \<rho> t"
    unfolding lits_ok_def by blast
next
  fix D xs As t \<rho> \<sigma> tn
  assume a: "s_litdef C D = Some (xs, As, t)"
    and r: "\<And>j. j < length xs \<Longrightarrow> \<rho> (xs ! j) \<in> elts (sem M \<sigma> \<rho> (As ! j))"
    and u: "tn \<in> lit_reach C t"
  from lo a r u show "node_ok C M \<sigma> \<rho> tn"
    unfolding lits_ok_def by blast
qed

end

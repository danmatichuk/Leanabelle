theory CIC_Check
  imports CIC
begin

text \<open>
  Derived rules for the proof-producing checker (\<open>cic_checker.ML\<close>). Each rule has the shape the
  checker needs: typing premises first, then equations whose left-hand side is a syntactic
  operation (instantiation, abstraction, \<dots>) that the simplifier evaluates, then closed side
  conditions.
\<close>

section \<open>Assumed metatheory\<close>

text \<open>
  The checker follows the kernel: it reduces terms without tracking their types. Turning such a
  reduction into a derivation needs two properties of the type theory that are not proved here.
  Every theorem the checker produces has \<open>well_behaved E\<close> as a hypothesis.
\<close>

definition subject_reduction :: "env \<Rightarrow> bool" where
  "subject_reduction E \<equiv> \<forall>\<Gamma> e e' \<tau>. E;\<Gamma> \<turnstile> e \<equiv> e' : \<tau> \<longrightarrow> E;\<Gamma> \<turnstile> e' : \<tau>"

definition unique_typing :: "env \<Rightarrow> bool" where
  "unique_typing E \<equiv> \<forall>\<Gamma> e A B. E;\<Gamma> \<turnstile> e : A \<longrightarrow> E;\<Gamma> \<turnstile> e : B \<longrightarrow> (\<exists>u. E;\<Gamma> \<turnstile> A \<equiv> B : Sort u)"

definition well_behaved :: "env \<Rightarrow> bool" where
  "well_behaved E \<equiv> subject_reduction E \<and> unique_typing E"

subsection \<open>Consequences\<close>

lemma wb_rhs: "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> b : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> b : \<tau>"
  by (auto simp: well_behaved_def subject_reduction_def)

lemma wb_lhs: "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> b : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> a : \<tau>"
  using wb_rhs typed_defeq.symm_eq by blast

lemma wb_unique:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> e : B \<Longrightarrow> \<exists>u. E;\<Gamma> \<turnstile> A \<equiv> B : Sort u"
  by (auto simp: well_behaved_def unique_typing_def)

text \<open>An equality holds at every type of its left-hand side.\<close>
lemma wb_retype:
  assumes wb: "well_behaved E" and eq: "E;\<Gamma> \<turnstile> a \<equiv> b : X" and ty: "E;\<Gamma> \<turnstile> a : \<tau>"
  shows "E;\<Gamma> \<turnstile> a \<equiv> b : \<tau>"
proof -
  from wb_unique[OF wb wb_lhs[OF wb eq] ty] obtain u where "E;\<Gamma> \<turnstile> X \<equiv> \<tau> : Sort u" ..
  with eq show ?thesis by (rule typed_defeq.conv_eq)
qed

section \<open>Reduction sequences\<close>

definition steps :: "env \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "steps E \<equiv> (hstep E)\<^sup>*\<^sup>*"

lemma steps1: "E \<turnstile> a \<leadsto> b \<Longrightarrow> steps E a b"
  by (auto simp: steps_def)

lemma steps_defeq:
  assumes wb: "well_behaved E"
  shows "steps E e e' \<Longrightarrow> E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
  unfolding steps_def
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (rule typed_defeq.refl_eq)
next
  case (step y z)
  from step.IH[OF step.prems] have eq: "E;\<Gamma> \<turnstile> e \<equiv> y : \<tau>" .
  from hstep_defeq[OF step.hyps(2) wb_rhs[OF wb eq]] have "E;\<Gamma> \<turnstile> y \<equiv> z : \<tau>" .
  with eq show ?case by (rule typed_defeq.trans_eq)
qed

lemma instB_Nil: "instB [] k e = e"
  by (induction e arbitrary: k) auto

lemma inst_params_self:
  "distinct ps \<Longrightarrow> length us = length ps \<Longrightarrow>
   map (inst_params ps us) ps = us"
  by (auto simp: list_eq_iff_nth_eq inst_params_def map_of_zip_nth)

lemma hsteps_major:
  assumes "strict E c = Some m" "m < length as"
  shows "(hstep E)\<^sup>*\<^sup>* (as ! m) a' \<Longrightarrow>
         (hstep E)\<^sup>*\<^sup>* (mkApps (Const c us) as) (mkApps (Const c us) (as[m := a']))"
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step y z)
  from assms step.hyps(2)
  have "E \<turnstile> mkApps (Const c us) (as[m := y]) \<leadsto> mkApps (Const c us) ((as[m := y])[m := z])"
    by (intro hstep.major) auto
  with step.IH show ?case by simp
qed

lemma S_refl: "steps E e e"
  by (simp add: steps_def)

lemma S_trans: "steps E a b \<Longrightarrow> steps E b c \<Longrightarrow> steps E a c"
  by (auto simp: steps_def)

lemma S_beta: "inst0 b a = r \<Longrightarrow> steps E (App (Lam A b) a) r"
  by (auto intro: steps1 hstep.beta)

lemma S_zeta: "inst0 b v = r \<Longrightarrow> steps E (LetE A v b nd) r"
  by (auto intro: steps1 hstep.zeta)

lemma S_delta:
  "(ps, 0, Const c (map level.Param ps), v) \<in> rules E \<Longrightarrow> distinct ps \<Longrightarrow>
   length us = length ps \<Longrightarrow> instLE ps us v = r \<Longrightarrow> steps E (Const c us) r"
proof -
  assume r: "(ps, 0, Const c (map level.Param ps), v) \<in> rules E" and d: "distinct ps"
    and len: "length us = length ps" and eq: "instLE ps us v = r"
  from hstep.rule[OF r len, of "[]"] d len eq show "steps E (Const c us) r"
    by (auto simp: inst_rule_def instB_Nil inst_params_self comp_def intro: steps1)
qed

lemma S_rule:
  "(ps, n, lhs, rhs) \<in> rules E \<Longrightarrow> length us = length ps \<Longrightarrow> length as = n \<Longrightarrow>
   inst_rule ps us as lhs = l \<Longrightarrow> inst_rule ps us as rhs = r \<Longrightarrow> steps E l r"
  by (auto intro: steps1 hstep.rule)

lemma S_proj:
  "structs E S = Some (ctor, np, nf) \<Longrightarrow> mkApps (Const ctor us) as = t \<Longrightarrow>
   length as = np + nf \<Longrightarrow> i < nf \<Longrightarrow> as ! (np + i) = r \<Longrightarrow> steps E (Proj S i t) r"
  by (auto intro: steps1 hstep.proj)

lemma S_app: "steps E f f' \<Longrightarrow> steps E (App f a) (App f' a)"
  unfolding steps_def
  by (induction rule: rtranclp_induct) (auto intro: hstep.app rtranclp.rtrancl_into_rtrancl)

lemma S_proj_arg: "steps E e e' \<Longrightarrow> steps E (Proj S i e) (Proj S i e')"
  unfolding steps_def
  by (induction rule: rtranclp_induct)
     (auto intro: hstep.proj_arg rtranclp.rtrancl_into_rtrancl)

lemma S_proj_lit: "lit_unfold l = r \<Longrightarrow> steps E (Proj S i (Lit l)) (Proj S i r)"
  by (auto intro: steps1 hstep.proj_lit)

lemma S_major:
  "strict E c = Some m \<Longrightarrow> steps E a a' \<Longrightarrow> mkApps (Const c us) as = t \<Longrightarrow>
   m < length as \<Longrightarrow> as ! m = a \<Longrightarrow> mkApps (Const c us) (as[m := a']) = t' \<Longrightarrow> steps E t t'"
  using hsteps_major[of E c m as a' us] by (auto simp: steps_def)

lemma S_major_lit:
  "strict E c = Some m \<Longrightarrow> mkApps (Const c us) as = t \<Longrightarrow> m < length as \<Longrightarrow>
   as ! m = Lit l \<Longrightarrow> mkApps (Const c us) (as[m := lit_unfold l]) = t' \<Longrightarrow> steps E t t'"
  by (auto intro: steps1 hstep.major_lit)

section \<open>Typing\<close>

lemma T_fvar: "\<Gamma> x = Some \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> FVar x : \<tau>"
  by (rule typed_defeq.fvar)

lemma T_sort: "E;\<Gamma> \<turnstile> Sort u : Sort (level.Succ u)"
  by (rule typed_defeq.sort)

lemma T_const:
  "constants E c = Some (ps, \<tau>) \<Longrightarrow> length us = length ps \<Longrightarrow> instLE ps us \<tau> = T \<Longrightarrow>
   E;\<Gamma> \<turnstile> Const c us : T"
  by (auto intro: typed_defeq.const)

lemma T_app:
  "E;\<Gamma> \<turnstile> f : ForallE A B \<Longrightarrow> E;\<Gamma> \<turnstile> a : A \<Longrightarrow> inst0 B a = T \<Longrightarrow> E;\<Gamma> \<turnstile> App f a : T"
  by (auto intro: typed_defeq.app)

lemma T_forall:
  "E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo : Sort v \<Longrightarrow> inst0 B (FVar x) = Bo \<Longrightarrow>
   \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<Longrightarrow> E;\<Gamma> \<turnstile> ForallE A B : Sort (level.IMax u v)"
  by (auto intro: typed_defeq.forall)

lemma T_lam:
  "E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo : \<tau> \<Longrightarrow> inst0 B (FVar x) = Bo \<Longrightarrow>
   \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<Longrightarrow> abs0 x \<tau> = T \<Longrightarrow> E;\<Gamma> \<turnstile> Lam A B : ForallE A T"
  by (auto intro: typed_defeq.lam)

lemma T_let:
  "E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> v : A \<Longrightarrow> E;\<Gamma> \<turnstile> Bo : \<tau> \<Longrightarrow> inst0 B v = Bo \<Longrightarrow>
   E;\<Gamma> \<turnstile> LetE A v B nd : \<tau>"
  by (auto intro: typed_defeq.letE)

lemma T_lit_nat: "E;\<Gamma> \<turnstile> Lit (literal.Nat n) : Const (Name STR ''Nat'') []"
  by (rule typed_defeq.lit_nat)

lemma T_lit_str: "E;\<Gamma> \<turnstile> Lit (literal.String s) : Const (Name STR ''String'') []"
  by (rule typed_defeq.lit_str)

text \<open>A projection out of a structure that is not a proposition.\<close>
lemma T_proj_data:
  "structs E S = Some (ctor, np, nf) \<Longrightarrow> constants E ctor = Some (ps, cty) \<Longrightarrow>
   E;\<Gamma> \<turnstile> e : T0 \<Longrightarrow> E;\<Gamma> \<turnstile> T0 : Sort l \<Longrightarrow> mkApps (Const S us) as = T0 \<Longrightarrow>
   evalL (\<lambda>_. 1) l \<noteq> 0 \<Longrightarrow> length us = length ps \<Longrightarrow> length as = np \<Longrightarrow> i < nf \<Longrightarrow>
   (case inst_foralls as (instLE ps us cty) of Some T \<Rightarrow> proj_type S e 0 i T | None \<Rightarrow> None)
     = Some \<tau> \<Longrightarrow>
   E;\<Gamma> \<turnstile> Proj S i e : \<tau>"
proof -
  assume s: "structs E S = Some (ctor, np, nf)" and c: "constants E ctor = Some (ps, cty)"
    and e: "E;\<Gamma> \<turnstile> e : T0" and T0: "E;\<Gamma> \<turnstile> T0 : Sort l" and eq: "mkApps (Const S us) as = T0"
    and nz: "evalL (\<lambda>_. 1) l \<noteq> 0" and l1: "length us = length ps" and l2: "length as = np"
    and lt: "i < nf"
    and cs: "(case inst_foralls as (instLE ps us cty) of Some T \<Rightarrow> proj_type S e 0 i T
              | None \<Rightarrow> None) = Some \<tau>"
  from cs obtain T where T: "inst_foralls as (instLE ps us cty) = Some T"
    and pt: "proj_type S e 0 i T = Some \<tau>"
    by (auto split: option.splits)
  from nz have "\<not> l \<approx>\<^sub>L level.Zero" by (auto simp: equivL_def)
  with e T0 show "E;\<Gamma> \<turnstile> Proj S i e : \<tau>"
    unfolding eq[symmetric]
    by (intro typed_defeq.proj[where l = l, OF s c l1 l2 lt _ T pt]) auto
qed

text \<open>A projection whose result is a proof; this is allowed for any structure.\<close>
lemma T_proj_prop:
  "structs E S = Some (ctor, np, nf) \<Longrightarrow> constants E ctor = Some (ps, cty) \<Longrightarrow>
   E;\<Gamma> \<turnstile> e : T0 \<Longrightarrow> E;\<Gamma> \<turnstile> T0 : Sort l \<Longrightarrow> E;\<Gamma> \<turnstile> \<tau> : Sort level.Zero \<Longrightarrow>
   mkApps (Const S us) as = T0 \<Longrightarrow> length us = length ps \<Longrightarrow> length as = np \<Longrightarrow> i < nf \<Longrightarrow>
   (case inst_foralls as (instLE ps us cty) of Some T \<Rightarrow> proj_type S e 0 i T | None \<Rightarrow> None)
     = Some \<tau> \<Longrightarrow>
   E;\<Gamma> \<turnstile> Proj S i e : \<tau>"
proof -
  assume s: "structs E S = Some (ctor, np, nf)" and c: "constants E ctor = Some (ps, cty)"
    and e: "E;\<Gamma> \<turnstile> e : T0" and T0: "E;\<Gamma> \<turnstile> T0 : Sort l"
    and p: "E;\<Gamma> \<turnstile> \<tau> : Sort level.Zero"
    and eq: "mkApps (Const S us) as = T0" and l1: "length us = length ps"
    and l2: "length as = np" and lt: "i < nf"
    and cs: "(case inst_foralls as (instLE ps us cty) of Some T \<Rightarrow> proj_type S e 0 i T
              | None \<Rightarrow> None) = Some \<tau>"
  from cs obtain T where T: "inst_foralls as (instLE ps us cty) = Some T"
    and pt: "proj_type S e 0 i T = Some \<tau>"
    by (auto split: option.splits)
  from e T0 p show "E;\<Gamma> \<turnstile> Proj S i e : \<tau>"
    unfolding eq[symmetric]
    by (intro typed_defeq.proj[where l = l, OF s c l1 l2 lt _ T pt]) auto
qed

lemma T_conv: "E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> A \<equiv> B : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> e : B"
  by (rule typed_defeq.conv)

lemma T_sort_conv: "E;\<Gamma> \<turnstile> e : Sort l \<Longrightarrow> l \<approx>\<^sub>L l' \<Longrightarrow> E;\<Gamma> \<turnstile> e : Sort l'"
  by (blast intro: typed_defeq.conv typed_defeq.sort_eq)

lemma T_steps: "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> steps E e e' \<Longrightarrow> E;\<Gamma> \<turnstile> e' : \<tau>"
  by (blast intro: wb_rhs steps_defeq)

lemma T_conv_steps:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> e : T \<Longrightarrow> E;\<Gamma> \<turnstile> T : Sort u \<Longrightarrow> steps E T T' \<Longrightarrow> E;\<Gamma> \<turnstile> e : T'"
  by (blast intro: typed_defeq.conv steps_defeq)

lemma T_conv_any:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> A \<equiv> B : X \<Longrightarrow> E;\<Gamma> \<turnstile> e : B"
  by (blast intro: typed_defeq.conv wb_retype)

section \<open>Definitional equality\<close>

text \<open>
  The checker produces equalities at whatever type is at hand and moves them to the type it
  needs with \<open>D_retype\<close>; that is where unique typing is used.
\<close>

lemma D_refl: "E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e : A"
  by (rule typed_defeq.refl_eq)

lemma D_symm: "E;\<Gamma> \<turnstile> a \<equiv> b : A \<Longrightarrow> E;\<Gamma> \<turnstile> b \<equiv> a : A"
  by (rule typed_defeq.symm_eq)

lemma D_retype:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> b : X \<Longrightarrow> E;\<Gamma> \<turnstile> a : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> b : \<tau>"
  by (rule wb_retype)

lemma D_trans_any:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> b : X \<Longrightarrow> E;\<Gamma> \<turnstile> b \<equiv> c : Y \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> c : X"
  by (blast intro: typed_defeq.trans_eq wb_retype wb_rhs)

lemma D_steps:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> steps E e e' \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
  by (blast intro: steps_defeq)

lemma D_wrap:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> E;\<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow> steps E a a' \<Longrightarrow> steps E b b' \<Longrightarrow>
   E;\<Gamma> \<turnstile> a' \<equiv> b' : X \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  assume wb: "well_behaved E" and a: "E;\<Gamma> \<turnstile> a : \<tau>a" and b: "E;\<Gamma> \<turnstile> b : \<tau>b"
    and sa: "steps E a a'" and sb: "steps E b b'" and eq: "E;\<Gamma> \<turnstile> a' \<equiv> b' : X"
  from steps_defeq[OF wb sa a] have 1: "E;\<Gamma> \<turnstile> a \<equiv> a' : \<tau>a" .
  from wb_retype[OF wb eq wb_rhs[OF wb 1]] have 2: "E;\<Gamma> \<turnstile> a' \<equiv> b' : \<tau>a" .
  from steps_defeq[OF wb sb b] have "E;\<Gamma> \<turnstile> b' \<equiv> b : \<tau>b" by (rule typed_defeq.symm_eq)
  from wb_retype[OF wb this wb_rhs[OF wb 2]] have 3: "E;\<Gamma> \<turnstile> b' \<equiv> b : \<tau>a" .
  from 1 2 3 show "E;\<Gamma> \<turnstile> a \<equiv> b : \<tau>a" by (blast intro: typed_defeq.trans_eq)
qed

lemma D_sort: "u \<approx>\<^sub>L v \<Longrightarrow> E;\<Gamma> \<turnstile> Sort u \<equiv> Sort v : Sort (level.Succ u)"
  by (rule typed_defeq.sort_eq)

lemma D_const:
  "constants E c = Some (ps, \<tau>) \<Longrightarrow> length us = length ps \<Longrightarrow> list_all2 (\<approx>\<^sub>L) us vs \<Longrightarrow>
   E;\<Gamma> \<turnstile> Const c us \<equiv> Const c vs : instLE ps us \<tau>"
  by (rule typed_defeq.const_eq)

lemma D_app:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> f : ForallE A B \<Longrightarrow> E;\<Gamma> \<turnstile> a : A \<Longrightarrow>
   E;\<Gamma> \<turnstile> f \<equiv> f' : X \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> a' : Y \<Longrightarrow> E;\<Gamma> \<turnstile> App f a \<equiv> App f' a' : inst0 B a"
  by (blast intro: typed_defeq.app_eq wb_retype)

lemma D_lam:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> A \<equiv> A' : X \<Longrightarrow>
   E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo \<equiv> Bo' : \<tau> \<Longrightarrow> inst0 B (FVar x) = Bo \<Longrightarrow> inst0 B' (FVar x) = Bo' \<Longrightarrow>
   \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<Longrightarrow> x \<notin> fvars B' \<Longrightarrow>
   E;\<Gamma> \<turnstile> Lam A B \<equiv> Lam A' B' : ForallE A (abs0 x \<tau>)"
proof -
  assume wb: "well_behaved E" and A: "E;\<Gamma> \<turnstile> A : Sort u" and AA: "E;\<Gamma> \<turnstile> A \<equiv> A' : X"
    and body: "E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo \<equiv> Bo' : \<tau>"
    and eqs: "inst0 B (FVar x) = Bo" "inst0 B' (FVar x) = Bo'"
    and fresh: "\<Gamma> x = None" "x \<notin> fvars B" "x \<notin> fvars B'"
  from wb_retype[OF wb AA A] body fresh
  show "E;\<Gamma> \<turnstile> Lam A B \<equiv> Lam A' B' : ForallE A (abs0 x \<tau>)"
    unfolding eqs[symmetric] by (intro typed_defeq.lam_eq) auto
qed

lemma D_forall:
  "well_behaved E \<Longrightarrow> E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> A \<equiv> A' : X \<Longrightarrow>
   E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo : Sort v \<Longrightarrow> E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo \<equiv> Bo' : Y \<Longrightarrow>
   inst0 B (FVar x) = Bo \<Longrightarrow> inst0 B' (FVar x) = Bo' \<Longrightarrow>
   \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<Longrightarrow> x \<notin> fvars B' \<Longrightarrow>
   E;\<Gamma> \<turnstile> ForallE A B \<equiv> ForallE A' B' : Sort (level.IMax u v)"
proof -
  assume wb: "well_behaved E" and A: "E;\<Gamma> \<turnstile> A : Sort u" and AA: "E;\<Gamma> \<turnstile> A \<equiv> A' : X"
    and Bo: "E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo : Sort v" and body: "E;\<Gamma>(x \<mapsto> A) \<turnstile> Bo \<equiv> Bo' : Y"
    and eqs: "inst0 B (FVar x) = Bo" "inst0 B' (FVar x) = Bo'"
    and fresh: "\<Gamma> x = None" "x \<notin> fvars B" "x \<notin> fvars B'"
  from wb_retype[OF wb AA A] wb_retype[OF wb body Bo] fresh
  show "E;\<Gamma> \<turnstile> ForallE A B \<equiv> ForallE A' B' : Sort (level.IMax u v)"
    unfolding eqs[symmetric] by (intro typed_defeq.forall_eq) auto
qed

lemma D_proj:
  "E;\<Gamma> \<turnstile> Proj S i e : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : T \<Longrightarrow> E;\<Gamma> \<turnstile> Proj S i e \<equiv> Proj S i e' : \<tau>"
  by (rule typed_defeq.proj_eq)

lemma D_eta: "E;\<Gamma> \<turnstile> e : ForallE A B \<Longrightarrow> E;\<Gamma> \<turnstile> Lam A (App e (BVar 0)) \<equiv> e : ForallE A B"
  by (rule typed_defeq.eta)

lemma D_irrel:
  "E;\<Gamma> \<turnstile> P : Sort level.Zero \<Longrightarrow> E;\<Gamma> \<turnstile> h : P \<Longrightarrow> E;\<Gamma> \<turnstile> h' : P \<Longrightarrow> E;\<Gamma> \<turnstile> h \<equiv> h' : P"
  by (rule typed_defeq.proof_irrel)

lemma D_lit: "E;\<Gamma> \<turnstile> Lit l : \<tau> \<Longrightarrow> lit_unfold l = r \<Longrightarrow> E;\<Gamma> \<turnstile> Lit l \<equiv> r : \<tau>"
  by (auto intro: typed_defeq.lit)

section \<open>Contexts\<close>

lemma ctx_empty: "Map.empty x = None"
  by simp

lemma ctx_fresh: "\<Gamma> x = None \<Longrightarrow> x \<noteq> y \<Longrightarrow> (\<Gamma>(y \<mapsto> A)) x = None"
  by simp

lemma ctx_here: "(\<Gamma>(x \<mapsto> A)) x = Some A"
  by simp

lemma ctx_there: "\<Gamma> y = Some \<tau> \<Longrightarrow> y \<noteq> x \<Longrightarrow> (\<Gamma>(x \<mapsto> A)) y = Some \<tau>"
  by simp

section \<open>Evaluating the syntactic operations\<close>

text \<open>Natural number literals are numerals, which the equations of \<open>lit_unfold\<close> do not match.\<close>
lemma lit_unfold_numeral:
  "lit_unfold (literal.Nat (numeral k)) =
     App (Const (Name STR ''Nat.succ'') []) (Lit (literal.Nat (pred_numeral k)))"
  by (simp add: numeral_eq_Suc)

text \<open>What the checker adds to the simpset.\<close>
lemmas cic_compute = inst0_def abs0_def inst_rule_def inst_params_def lit_unfold_numeral

end

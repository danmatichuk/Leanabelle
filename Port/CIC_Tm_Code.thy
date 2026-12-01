theory CIC_Tm_Code
  imports CIC_Base.CIC_SRun
begin

text \<open>
  Code generation for terms: in the generated code a term (\<open>tm\<close>, \<open>body\<close>) is an expression whose
  compound nodes carry what is asked of them often: a hash, the free variables, the largest
  free variable, and the bound of the loose bound variables (\<open>cexpr\<close>), as in Lean's kernel. What
  a request needs of its terms is then looked up instead of computed by a walk over the whole
  term, and substitution and abstraction leave a subterm that they cannot change as it is, so
  that it stays shared. The data are computed by the constructors (\<open>xApp\<close> and so on), from
  those of the parts; \<open>cache\<close> gives the representation of an expression. Nothing here concerns
  the logic: \<open>tm\<close> and \<open>body\<close> are what they were, with these as their code representations.
\<close>

section \<open>What is kept at a node\<close>

text \<open>The bound of the loose bound variables (the hash is \<open>hash_full\<close>, \<open>CIC_SRun\<close>).\<close>
primrec lbr :: "expr \<Rightarrow> nat" where
  "lbr (BVar i) = Suc i"
| "lbr (FVar x) = 0"
| "lbr (Sort l) = 0"
| "lbr (Const c us) = 0"
| "lbr (App f a) = max (lbr f) (lbr a)"
| "lbr (Lam A b) = max (lbr A) (lbr b - 1)"
| "lbr (ForallE A b) = max (lbr A) (lbr b - 1)"
| "lbr (LetE A v b nd) = max (lbr A) (max (lbr v) (lbr b - 1))"
| "lbr (Lit l) = 0"
| "lbr (Proj S i e) = lbr e"

lemma lcAt_lbr: "lcAt k e \<longleftrightarrow> lbr e \<le> k"
  by (induction e arbitrary: k) auto

section \<open>Expressions with what is kept\<close>

datatype cinfo = CInfo (ci_hash: integer) (ci_fvl: "fvarId list") (ci_mfv: nat) (ci_lbr: nat)

datatype cexpr =
    XBVar nat
  | XFVar fvarId
  | XSort level
  | XConst name "level list"
  | XApp cinfo cexpr cexpr
  | XLam cinfo cexpr cexpr
  | XPi cinfo cexpr cexpr
  | XLet cinfo cexpr cexpr cexpr bool
  | XLit literal
  | XProj cinfo name nat cexpr

primrec erase :: "cexpr \<Rightarrow> expr" where
  "erase (XBVar i) = BVar i"
| "erase (XFVar x) = FVar x"
| "erase (XSort l) = Sort l"
| "erase (XConst c us) = Const c us"
| "erase (XApp _ f a) = App (erase f) (erase a)"
| "erase (XLam _ A b) = Lam (erase A) (erase b)"
| "erase (XPi _ A b) = ForallE (erase A) (erase b)"
| "erase (XLet _ A v b nd) = LetE (erase A) (erase v) (erase b) nd"
| "erase (XLit l) = Lit l"
| "erase (XProj _ S i e) = Proj S i (erase e)"

fun chash :: "cexpr \<Rightarrow> integer" where
  "chash (XApp i _ _) = ci_hash i"
| "chash (XLam i _ _) = ci_hash i"
| "chash (XPi i _ _) = ci_hash i"
| "chash (XLet i _ _ _ _) = ci_hash i"
| "chash (XProj i _ _ _) = ci_hash i"
| "chash e = hash_full (erase e)"

fun cfvl :: "cexpr \<Rightarrow> fvarId list" where
  "cfvl (XApp i _ _) = ci_fvl i"
| "cfvl (XLam i _ _) = ci_fvl i"
| "cfvl (XPi i _ _) = ci_fvl i"
| "cfvl (XLet i _ _ _ _) = ci_fvl i"
| "cfvl (XProj i _ _ _) = ci_fvl i"
| "cfvl (XFVar x) = [x]"
| "cfvl _ = []"

fun cmfv :: "cexpr \<Rightarrow> nat" where
  "cmfv (XApp i _ _) = ci_mfv i"
| "cmfv (XLam i _ _) = ci_mfv i"
| "cmfv (XPi i _ _) = ci_mfv i"
| "cmfv (XLet i _ _ _ _) = ci_mfv i"
| "cmfv (XProj i _ _ _) = ci_mfv i"
| "cmfv (XFVar x) = x"
| "cmfv _ = 0"

fun clbr :: "cexpr \<Rightarrow> nat" where
  "clbr (XApp i _ _) = ci_lbr i"
| "clbr (XLam i _ _) = ci_lbr i"
| "clbr (XPi i _ _) = ci_lbr i"
| "clbr (XLet i _ _ _ _) = ci_lbr i"
| "clbr (XProj i _ _ _) = ci_lbr i"
| "clbr (XBVar i) = Suc i"
| "clbr _ = 0"

subsection \<open>The constructors, which compute what is kept\<close>

definition xApp :: "cexpr \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "xApp f a = XApp (CInfo ((chash f * 31 + chash a * 17 + 11) mod 1000003)
     (umerge (cfvl f) (cfvl a)) (max (cmfv f) (cmfv a)) (max (clbr f) (clbr a))) f a"

definition xLam :: "cexpr \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "xLam A b = XLam (CInfo ((chash A * 37 + chash b * 19 + 13) mod 1000003)
     (umerge (cfvl A) (cfvl b)) (max (cmfv A) (cmfv b)) (max (clbr A) (clbr b - 1))) A b"

definition xPi :: "cexpr \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "xPi A b = XPi (CInfo ((chash A * 41 + chash b * 23 + 17) mod 1000003)
     (umerge (cfvl A) (cfvl b)) (max (cmfv A) (cmfv b)) (max (clbr A) (clbr b - 1))) A b"

definition xLet :: "cexpr \<Rightarrow> cexpr \<Rightarrow> cexpr \<Rightarrow> bool \<Rightarrow> cexpr" where
  "xLet A v b nd = XLet (CInfo ((chash A * 43 + chash v * 29 + chash b * 3 + (if nd then 20 else 19)) mod 1000003)
     (umerge (cfvl A) (umerge (cfvl v) (cfvl b))) (max (cmfv A) (max (cmfv v) (cmfv b)))
     (max (clbr A) (max (clbr v) (clbr b - 1)))) A v b nd"

definition xProj :: "name \<Rightarrow> nat \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "xProj S i e = XProj (CInfo ((chash e * 47 + integer_of_nat i + 29) mod 1000003)
     (cfvl e) (cmfv e) (clbr e)) S i e"

lemmas xcons_defs = xApp_def xLam_def xPi_def xLet_def xProj_def

primrec cache :: "expr \<Rightarrow> cexpr" where
  "cache (BVar i) = XBVar i"
| "cache (FVar x) = XFVar x"
| "cache (Sort l) = XSort l"
| "cache (Const c us) = XConst c us"
| "cache (App f a) = xApp (cache f) (cache a)"
| "cache (Lam A b) = xLam (cache A) (cache b)"
| "cache (ForallE A b) = xPi (cache A) (cache b)"
| "cache (LetE A v b nd) = xLet (cache A) (cache v) (cache b) nd"
| "cache (Lit l) = XLit l"
| "cache (Proj S i e) = xProj S i (cache e)"

lemma erase_x [simp]:
  "erase (xApp f a) = App (erase f) (erase a)"
  "erase (xLam A b) = Lam (erase A) (erase b)"
  "erase (xPi A b) = ForallE (erase A) (erase b)"
  "erase (xLet A v b nd) = LetE (erase A) (erase v) (erase b) nd"
  "erase (xProj S i e) = Proj S i (erase e)"
  by (simp_all add: xcons_defs)

lemma erase_cache [simp]: "erase (cache e) = e"
  by (induction e) simp_all

lemma chash_cache [simp]: "chash (cache e) = hash_full e"
  by (induction e) (simp_all add: xcons_defs)

lemma fvl_simps:
  "fvl (BVar i) = []" "fvl (FVar x) = [x]" "fvl (Sort l) = []" "fvl (Const c us) = []"
  "fvl (App f a) = umerge (fvl f) (fvl a)" "fvl (Lam A b) = umerge (fvl A) (fvl b)"
  "fvl (ForallE A b) = umerge (fvl A) (fvl b)"
  "fvl (LetE A v b nd) = umerge (fvl A) (umerge (fvl v) (fvl b))"
  "fvl (Lit lt) = []" "fvl (Proj S i e) = fvl e"
  by (subst fvl_code; simp)+

lemma cfvl_cache [simp]: "cfvl (cache e) = fvl e"
  by (induction e) (simp_all add: xcons_defs fvl_simps)

lemma cmfv_cache [simp]: "cmfv (cache e) = mfv e"
  by (induction e) (simp_all add: xcons_defs)

lemma clbr_cache [simp]: "clbr (cache e) = lbr e"
  by (induction e) (simp_all add: xcons_defs)

text \<open>
  Equality of representations is ML's structural equality, which takes a term to be equal to
  itself at once: equal terms are often the same object (a subterm shared by the conversion or
  left as it is by substitution), and the walk over them is then saved.
\<close>
code_printing constant "HOL.equal :: cexpr \<Rightarrow> cexpr \<Rightarrow> bool" \<rightharpoonup> (SML) infixl 6 "="

section \<open>Terms and bodies represented so\<close>

text \<open>
  A representation is valid if what it keeps is what \<open>cache\<close> computes. \<open>tm\<close> and \<open>body\<close> are in
  one-to-one correspondence with the valid representations of their expressions; with that as
  their lifting setup, the code generator represents them so.
\<close>
definition valid :: "cexpr \<Rightarrow> bool" where
  "valid c \<longleftrightarrow> c = cache (erase c)"

definition ctm :: "tm \<Rightarrow> cexpr" where "ctm t = cache (Rep_tm t)"
definition tm_c :: "cexpr \<Rightarrow> tm" where "tm_c c = Abs_tm (erase c)"
definition cbody :: "body \<Rightarrow> cexpr" where "cbody b = cache (Rep_body b)"
definition body_c :: "cexpr \<Rightarrow> body" where "body_c c = Abs_body (erase c)"

lemma valid_cache [simp]: "valid (cache e)"
  by (simp add: valid_def)

lemma td_tm: "type_definition ctm tm_c {c. valid c \<and> lcAt 0 (erase c)}"
proof
  fix t show "ctm t \<in> {c. valid c \<and> lcAt 0 (erase c)}"
    using Rep_tm[of t] by (simp add: ctm_def)
  show "tm_c (ctm t) = t" by (simp add: ctm_def tm_c_def Rep_tm_inverse)
next
  fix c assume "c \<in> {c. valid c \<and> lcAt 0 (erase c)}"
  then show "ctm (tm_c c) = c"
    by (simp add: ctm_def tm_c_def Abs_tm_inverse valid_def)
qed

lemma td_body: "type_definition cbody body_c {c. valid c \<and> lcAt 1 (erase c)}"
proof
  fix b show "cbody b \<in> {c. valid c \<and> lcAt 1 (erase c)}"
    using Rep_body[of b] by (simp add: cbody_def)
  show "body_c (cbody b) = b" by (simp add: cbody_def body_c_def Rep_body_inverse)
next
  fix c assume "c \<in> {c. valid c \<and> lcAt 1 (erase c)}"
  then show "cbody (body_c c) = c"
    by (simp add: cbody_def body_c_def Abs_body_inverse valid_def)
qed

setup_lifting td_tm
setup_lifting td_body

lemma valid_cacheE: "valid c \<Longrightarrow> (\<And>e. c = cache e \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: valid_def)

section \<open>Operations on the representations\<close>

text \<open>Instantiation, abstraction: a subterm without what they change is returned as it is.\<close>
primrec cinst :: "cexpr \<Rightarrow> cexpr \<Rightarrow> nat \<Rightarrow> cexpr" where
  "cinst (XBVar i) a k = (if i < k then XBVar i else if i = k then a else XBVar (i - 1))"
| "cinst (XFVar x) a k = XFVar x"
| "cinst (XSort l) a k = XSort l"
| "cinst (XConst c us) a k = XConst c us"
| "cinst (XApp ci f x) a k =
     (if ci_lbr ci \<le> k then XApp ci f x else xApp (cinst f a k) (cinst x a k))"
| "cinst (XLam ci A b) a k =
     (if ci_lbr ci \<le> k then XLam ci A b else xLam (cinst A a k) (cinst b a (Suc k)))"
| "cinst (XPi ci A b) a k =
     (if ci_lbr ci \<le> k then XPi ci A b else xPi (cinst A a k) (cinst b a (Suc k)))"
| "cinst (XLet ci A v b nd) a k =
     (if ci_lbr ci \<le> k then XLet ci A v b nd
      else xLet (cinst A a k) (cinst v a k) (cinst b a (Suc k)) nd)"
| "cinst (XLit l) a k = XLit l"
| "cinst (XProj ci S i e) a k = (if ci_lbr ci \<le> k then XProj ci S i e else xProj S i (cinst e a k))"

lemma lbr_instB_id: "lbr e \<le> k \<Longrightarrow> instB as k e = e"
  by (rule instB_lcAt) (simp add: lcAt_lbr)

lemma cinst_cache: "cinst (cache e) (cache a) k = cache (instB [a] k e)"
proof (induction e arbitrary: k)
  case (App f x) show ?case
    using App lbr_instB_id[of "App f x" k "[a]"] by (simp add: xApp_def)
next
  case (Lam A b) show ?case
    using Lam lbr_instB_id[of "Lam A b" k "[a]"] by (simp add: xLam_def)
next
  case (ForallE A b) show ?case
    using ForallE lbr_instB_id[of "ForallE A b" k "[a]"] by (simp add: xPi_def)
next
  case (LetE A v b nd) show ?case
    using LetE lbr_instB_id[of "LetE A v b nd" k "[a]"] by (simp add: xLet_def)
next
  case (Proj S i e) show ?case
    using Proj lbr_instB_id[of "Proj S i e" k "[a]"] by (simp add: xProj_def)
qed simp_all

primrec cabs :: "cexpr \<Rightarrow> fvarId \<Rightarrow> nat \<Rightarrow> cexpr" where
  "cabs (XBVar i) x k = XBVar i"
| "cabs (XFVar y) x k = (if y = x then XBVar k else XFVar y)"
| "cabs (XSort l) x k = XSort l"
| "cabs (XConst c us) x k = XConst c us"
| "cabs (XApp ci f a) x k =
     (if x \<notin> list.set (ci_fvl ci) then XApp ci f a else xApp (cabs f x k) (cabs a x k))"
| "cabs (XLam ci A b) x k =
     (if x \<notin> list.set (ci_fvl ci) then XLam ci A b else xLam (cabs A x k) (cabs b x (Suc k)))"
| "cabs (XPi ci A b) x k =
     (if x \<notin> list.set (ci_fvl ci) then XPi ci A b else xPi (cabs A x k) (cabs b x (Suc k)))"
| "cabs (XLet ci A v b nd) x k =
     (if x \<notin> list.set (ci_fvl ci) then XLet ci A v b nd
      else xLet (cabs A x k) (cabs v x k) (cabs b x (Suc k)) nd)"
| "cabs (XLit l) x k = XLit l"
| "cabs (XProj ci S i e) x k =
     (if x \<notin> list.set (ci_fvl ci) then XProj ci S i e else xProj S i (cabs e x k))"

lemma absF_nofv: "x \<notin> fvars e \<Longrightarrow> absF x k e = e"
  by (induction e arbitrary: k) auto

lemma set_fvl [simp]: "list.set (fvl e) = fvars e"
  by (simp add: fvl_def)

lemma cabs_cache: "cabs (cache e) x k = cache (absF x k e)"
proof (induction e arbitrary: k)
  case (App f a) show ?case
    using App absF_nofv[of x "App f a" k] by (simp add: xApp_def fvl_simps umerge_set)
next
  case (Lam A b) show ?case
    using Lam absF_nofv[of x "Lam A b" k] by (simp add: xLam_def fvl_simps umerge_set)
next
  case (ForallE A b) show ?case
    using ForallE absF_nofv[of x "ForallE A b" k] by (simp add: xPi_def fvl_simps umerge_set)
next
  case (LetE A v b nd) show ?case
    using LetE absF_nofv[of x "LetE A v b nd" k] by (simp add: xLet_def fvl_simps umerge_set)
next
  case (Proj S i e) show ?case
    using Proj absF_nofv[of x "Proj S i e" k] by (simp add: xProj_def fvl_simps)
qed simp_all

primrec cinstL :: "name list \<Rightarrow> level list \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "cinstL ps us (XBVar i) = XBVar i"
| "cinstL ps us (XFVar x) = XFVar x"
| "cinstL ps us (XSort l) = XSort (substL (inst_params ps us) l)"
| "cinstL ps us (XConst c ls) = XConst c (map (substL (inst_params ps us)) ls)"
| "cinstL ps us (XApp _ f a) = xApp (cinstL ps us f) (cinstL ps us a)"
| "cinstL ps us (XLam _ A b) = xLam (cinstL ps us A) (cinstL ps us b)"
| "cinstL ps us (XPi _ A b) = xPi (cinstL ps us A) (cinstL ps us b)"
| "cinstL ps us (XLet _ A v b nd) = xLet (cinstL ps us A) (cinstL ps us v) (cinstL ps us b) nd"
| "cinstL ps us (XLit l) = XLit l"
| "cinstL ps us (XProj _ S i e) = xProj S i (cinstL ps us e)"

lemma cinstL_cache: "cinstL ps us (cache e) = cache (instLE ps us e)"
  by (induction e) (simp_all add: xcons_defs)

fun cspine :: "cexpr \<Rightarrow> cexpr list \<Rightarrow> cexpr \<times> cexpr list" where
  "cspine (XApp _ f a) as = cspine f (a # as)"
| "cspine c as = (c, as)"

section \<open>The operations on terms, through the representations\<close>

lift_definition tFVar_c :: "fvarId \<Rightarrow> tm" is XFVar by (simp add: valid_def)
lift_definition tSort_c :: "level \<Rightarrow> tm" is XSort by (simp add: valid_def)
lift_definition tConst_c :: "name \<Rightarrow> level list \<Rightarrow> tm" is XConst by (simp add: valid_def)
lift_definition tLit_c :: "literal \<Rightarrow> tm" is XLit by (simp add: valid_def)
lift_definition tApp_c :: "tm \<Rightarrow> tm \<Rightarrow> tm" is xApp
  by (auto simp: valid_def)
lift_definition tLam_c :: "tm \<Rightarrow> body \<Rightarrow> tm" is xLam
  by (auto simp: valid_def)
lift_definition tPi_c :: "tm \<Rightarrow> body \<Rightarrow> tm" is xPi
  by (auto simp: valid_def)
lift_definition tLet_c :: "tm \<Rightarrow> tm \<Rightarrow> body \<Rightarrow> bool \<Rightarrow> tm" is xLet
  by (auto simp: valid_def)
lift_definition tProj_c :: "name \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" is xProj
  by (auto simp: valid_def)
lift_definition tLitUnfold_c :: "literal \<Rightarrow> tm" is "\<lambda>l. cache (lit_unfold l)"
  by (simp add: lcAt_lit_unfold)

lift_definition bopen_c :: "body \<Rightarrow> tm \<Rightarrow> tm" is "\<lambda>b a. cinst b a 0"
  by (auto elim!: valid_cacheE simp: cinst_cache lcAt_inst0[unfolded inst0_def])
lift_definition bclose_c :: "fvarId \<Rightarrow> tm \<Rightarrow> body" is "\<lambda>x t. cabs t x 0"
  by (auto elim!: valid_cacheE simp: cabs_cache lcAt_absF)
lift_definition tInstL_c :: "name list \<Rightarrow> level list \<Rightarrow> tm \<Rightarrow> tm" is cinstL
  by (auto elim!: valid_cacheE simp: cinstL_cache lcAt_instLE)

lemma valid_parts:
  "valid (XApp i f a) \<Longrightarrow> valid f \<and> valid a"
  "valid (XLam i A b) \<Longrightarrow> valid A \<and> valid b"
  "valid (XPi i A b) \<Longrightarrow> valid A \<and> valid b"
  "valid (XLet i A v b nd) \<Longrightarrow> valid A \<and> valid v \<and> valid b"
  "valid (XProj i S j e) \<Longrightarrow> valid e"
  by (simp_all add: valid_def xcons_defs)

lemma valid_XSort [simp]: "valid (XSort l)"
  by (simp add: valid_def)

text \<open>The parts of a term, for taking it apart (\<open>tview\<close>, \<open>tspine\<close>); a dummy where there is none.\<close>
lift_definition tsub1 :: "tm \<Rightarrow> tm" is
  "\<lambda>c. case c of XApp _ f _ \<Rightarrow> f | XLam _ A _ \<Rightarrow> A | XPi _ A _ \<Rightarrow> A | XLet _ A _ _ _ \<Rightarrow> A
     | XProj _ _ _ e \<Rightarrow> e | _ \<Rightarrow> XSort level.Zero"
  by (auto split: cexpr.splits dest: valid_parts)
lift_definition tsub2 :: "tm \<Rightarrow> tm" is
  "\<lambda>c. case c of XApp _ _ a \<Rightarrow> a | XLet _ _ v _ _ \<Rightarrow> v | _ \<Rightarrow> XSort level.Zero"
  by (auto split: cexpr.splits dest: valid_parts)
lift_definition tbody :: "tm \<Rightarrow> body" is
  "\<lambda>c. case c of XLam _ _ b \<Rightarrow> b | XPi _ _ b \<Rightarrow> b | XLet _ _ _ b _ \<Rightarrow> b | _ \<Rightarrow> XSort level.Zero"
  by (auto split: cexpr.splits dest: valid_parts)
lift_definition tm_mk :: "expr \<Rightarrow> tm" is "\<lambda>e. if lcAt 0 e then cache e else XSort level.Zero"
  by (simp add: valid_def)

section \<open>The code equations\<close>

lemma ctm_inj: "ctm x = ctm y \<Longrightarrow> x = y"
  using type_definition.Rep_inject[OF td_tm] by blast

lemma cbody_inj: "cbody x = cbody y \<Longrightarrow> x = y"
  using type_definition.Rep_inject[OF td_body] by blast

lemma erase_ctm [simp]: "erase (ctm t) = Rep_tm t"
  by (simp add: ctm_def)

lemma erase_cbody [simp]: "erase (cbody b) = Rep_body b"
  by (simp add: cbody_def)

text \<open>To show that an operation and its version here agree: by the expressions.\<close>
lemma tm_eqI: "Rep_tm x = erase (ctm y) \<Longrightarrow> x = y"
  by (simp add: Rep_tm_inject)

lemma body_eqI: "Rep_body x = erase (cbody y) \<Longrightarrow> x = y"
  by (simp add: Rep_body_inject)

lemma Rep_tm_eq: "Rep_tm x = e \<Longrightarrow> x = Abs_tm e"
  by (metis Rep_tm_inverse)

lemma Rep_body_eq: "Rep_body x = e \<Longrightarrow> x = Abs_body e"
  by (metis Rep_body_inverse)

lemma tm_cons_code [code]:
  "tFVar x = tFVar_c x" "tSort l = tSort_c l" "tConst c us = tConst_c c us" "tLit lt = tLit_c lt"
  "tApp f a = tApp_c f a" "tLam A b = tLam_c A b" "tPi A b = tPi_c A b"
  "tLet A v b nd = tLet_c A v b nd" "tProj S i e = tProj_c S i e"
  "tLitUnfold lt = tLitUnfold_c lt"
  by (rule tm_eqI,
      simp only: tFVar_c.rep_eq tSort_c.rep_eq tConst_c.rep_eq tLit_c.rep_eq tApp_c.rep_eq
        tLam_c.rep_eq tPi_c.rep_eq tLet_c.rep_eq tProj_c.rep_eq tLitUnfold_c.rep_eq,
      simp add: tFVar.rep_eq tSort.rep_eq tConst.rep_eq tLit.rep_eq tApp.rep_eq tLam.rep_eq
        tPi.rep_eq tLet.rep_eq tProj.rep_eq tLitUnfold.rep_eq)+

lemma tApps_foldl [code]: "tApps h as = foldl tApp h as"
proof -
  have "Rep_tm (foldl tApp h as) = mkApps (Rep_tm h) (map Rep_tm as)" for h
    by (induction as arbitrary: h) (simp_all add: tApp.rep_eq)
  then show ?thesis by (simp add: Rep_tm_inject[symmetric] tApps.rep_eq)
qed

lemma bopen_code [code]: "bopen b a = bopen_c b a"
  by (rule tm_eqI, simp only: bopen_c.rep_eq)
     (simp add: ctm_def cbody_def bopen.rep_eq inst0_def cinst_cache)

lemma bclose_code [code]: "bclose x t = bclose_c x t"
  by (rule body_eqI, simp only: bclose_c.rep_eq)
     (simp add: ctm_def cbody_def bclose.rep_eq abs0_def cabs_cache)

lemma tInstL_code [code]: "tInstL ps us t = tInstL_c ps us t"
  by (rule tm_eqI, simp only: tInstL_c.rep_eq) (simp add: ctm_def tInstL.rep_eq cinstL_cache)

lemma tMaxFV_code [code]: "tMaxFV t = cmfv (ctm t)"
  by (simp add: ctm_def tMaxFV.rep_eq)

fun cpis :: "cexpr \<Rightarrow> nat" where
  "cpis (XPi _ _ b) = Suc (cpis b)"
| "cpis _ = 0"

lemma cpis_cache: "cpis (cache e) = npis e"
  by (induction e) (simp_all add: xcons_defs)

lemma tpis_code [code]: "tpis t = cpis (ctm t)"
  by (simp add: ctm_def tpis.rep_eq cpis_cache)

lemma bMaxFV_code [code]: "bMaxFV b = cmfv (cbody b)"
  by (simp add: cbody_def bMaxFV.rep_eq)

lemma tfvl_c_code [code]: "tfvl t = cfvl (ctm t)"
  by (simp add: ctm_def tfvl_code)

lemma Rep_tm_code [code]: "Rep_tm t = erase (ctm t)"
  by simp

lemma Rep_body_code [code]: "Rep_body b = erase (cbody b)"
  by simp

lemma equal_tm_code [code]: "HOL.equal t u \<longleftrightarrow> ctm t = ctm u"
  by (auto simp: equal_eq dest: ctm_inj)

lemma equal_body_code [code]: "HOL.equal b c \<longleftrightarrow> cbody b = cbody c"
  by (auto simp: equal_eq dest: cbody_inj)

lemma tm_of_code [code]: "tm_of e = (if lcAt 0 e then Some (tm_mk e) else None)"
proof -
  have "lcAt 0 e \<Longrightarrow> tm_mk e = Abs_tm e"
    by (rule Rep_tm_eq) (simp add: Rep_tm_code tm_mk.rep_eq del: erase_ctm)
  then show ?thesis by (simp add: tm_of_def)
qed

subsection \<open>Taking a term apart\<close>

lemma parts_of:
  assumes "Rep_tm t = e"
  shows "tsub1 t = Abs_tm (case e of App f _ \<Rightarrow> f | Lam A _ \<Rightarrow> A | ForallE A _ \<Rightarrow> A
      | LetE A _ _ _ \<Rightarrow> A | Proj _ _ x \<Rightarrow> x | _ \<Rightarrow> Sort level.Zero)"
    and "tsub2 t = Abs_tm (case e of App _ a \<Rightarrow> a | LetE _ v _ _ \<Rightarrow> v | _ \<Rightarrow> Sort level.Zero)"
    and "tbody t = Abs_body (case e of Lam _ b \<Rightarrow> b | ForallE _ b \<Rightarrow> b | LetE _ _ b _ \<Rightarrow> b
      | _ \<Rightarrow> Sort level.Zero)"
proof -
  have c: "ctm t = cache e" by (simp add: ctm_def assms)
  show "tsub1 t = Abs_tm (case e of App f _ \<Rightarrow> f | Lam A _ \<Rightarrow> A | ForallE A _ \<Rightarrow> A
      | LetE A _ _ _ \<Rightarrow> A | Proj _ _ x \<Rightarrow> x | _ \<Rightarrow> Sort level.Zero)"
    by (rule Rep_tm_eq, subst erase_ctm[symmetric], subst tsub1.rep_eq)
       (cases e; simp add: c xcons_defs)
  show "tsub2 t = Abs_tm (case e of App _ a \<Rightarrow> a | LetE _ v _ _ \<Rightarrow> v | _ \<Rightarrow> Sort level.Zero)"
    by (rule Rep_tm_eq, subst erase_ctm[symmetric], subst tsub2.rep_eq)
       (cases e; simp add: c xcons_defs)
  show "tbody t = Abs_body (case e of Lam _ b \<Rightarrow> b | ForallE _ b \<Rightarrow> b | LetE _ _ b _ \<Rightarrow> b
      | _ \<Rightarrow> Sort level.Zero)"
    by (rule Rep_body_eq, subst erase_cbody[symmetric], subst tbody.rep_eq)
       (cases e; simp add: c xcons_defs)
qed

lemma tview_code [code]:
  "tview t = (case ctm t of
      XBVar _ \<Rightarrow> VBad
    | XFVar x \<Rightarrow> VFVar x
    | XSort l \<Rightarrow> VSort l
    | XConst c us \<Rightarrow> VConst c us
    | XApp _ _ _ \<Rightarrow> VApp (tsub1 t) (tsub2 t)
    | XLam _ _ _ \<Rightarrow> VLam (tsub1 t) (tbody t)
    | XPi _ _ _ \<Rightarrow> VPi (tsub1 t) (tbody t)
    | XLet _ _ _ _ nd \<Rightarrow> VLet (tsub1 t) (tsub2 t) (tbody t) nd
    | XLit l \<Rightarrow> VLit l
    | XProj _ S i _ \<Rightarrow> VProj S i (tsub1 t))"
proof -
  obtain e where e: "Rep_tm t = e" by simp
  show ?thesis
    by (cases e) (simp_all add: tview_def e parts_of[OF e] ctm_def xcons_defs)
qed

text \<open>The head and arguments of an application, the arguments \<open>as\<close> appended.\<close>
definition tspine_from :: "tm \<Rightarrow> tm list \<Rightarrow> tm \<times> tm list" where
  "tspine_from t as = (let (h, bs) = tspine t in (h, bs @ as))"

lemma spine_aux_append: "spine_aux e (as @ bs) = (fst (spine_aux e as), snd (spine_aux e as) @ bs)"
  by (induction e as rule: spine_aux.induct) simp_all

lemma tspine_from_code [code]:
  "tspine_from t as = (case ctm t of
      XApp _ _ _ \<Rightarrow> tspine_from (tsub1 t) (tsub2 t # as)
    | _ \<Rightarrow> (t, as))"
proof -
  obtain e where e: "Rep_tm t = e" by simp
  show ?thesis
  proof (cases e)
    case (App f a)
    have f: "Rep_tm (Abs_tm f) = f" and a: "Rep_tm (Abs_tm a) = a"
      using Rep_tm[of t] by (simp_all add: e App Abs_tm_inverse)
    have "spine_aux (App f a) [] = (fst (spine_aux f []), snd (spine_aux f []) @ [a])"
      using spine_aux_append[of f "[]" "[a]"] by simp
    then show ?thesis
      by (simp add: tspine_from_def tspine_def e App parts_of[OF e] ctm_def xApp_def f
          split_beta Rep_tm_inverse)
  qed (use Rep_tm_eq[OF e, symmetric] in \<open>simp_all add: tspine_from_def tspine_def e ctm_def xcons_defs\<close>)
qed

lemma tspine_code [code]: "tspine t = tspine_from t []"
  by (simp add: tspine_from_def split_beta)

lemma hash_tm_code [code]: "hash_tm t = chash (ctm t)"
  by (simp add: ctm_def hash_tm.rep_eq)

section \<open>Substitution and abstraction that keep the sharing of their input\<close>

text \<open>
  \<open>cinst\<close> and \<open>cabs\<close> walk their input as a tree: a shared subterm that they change is rebuilt
  once for every path to it, so that a body that is small as a graph can become millions of
  fresh nodes (opening binders in the well-founded recursion machinery, \<open>WellFounded.fix\<close>),
  which equality then walks as a tree again. In the generated code a call therefore remembers
  what it made of each compound node that it changes, at each depth: \<open>pmemo T h k c f\<close> is the
  value that \<open>T\<close> has for the node \<open>c\<close> (by pointer, under its hash \<open>h\<close>) at \<open>k\<close>, or else \<open>f ()\<close>,
  which is then kept. The table is made for the call (\<open>PTab\<close>) and dropped after it. In the logic
  \<open>pmemo\<close> is \<open>f ()\<close>.
\<close>
datatype ('a, 'v) ptab = PTab

definition pmemo :: "('a, 'v) ptab \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> 'a \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "pmemo T h k c f = f ()"

code_printing
  code_module PMemo \<rightharpoonup> (SML) \<open>
structure PMemo =
struct
  (*one-element arrays as mutable cells: the buckets of (hash, depth, node, value), and the
    number of entries*)
  type ('a, 'v) tab = {arr: (IntInf.int * IntInf.int * 'a * 'v) list array array, count: int array};
  fun new () : ('a, 'v) tab = {arr = Array.array (1, Array.array (64, [])), count = Array.array (1, 0)};
  fun slot n h k = IntInf.toInt (IntInf.mod (h * 31 + k, IntInf.fromInt n));
  fun memo ({arr, count}: ('a, 'v) tab) (h: IntInf.int) (k: IntInf.int) (c: 'a) (f: unit -> 'v) : 'v =
    let
      fun find [] = NONE
        | find ((h', k', c', v) :: rest) =
            if h' = h andalso k' = k andalso PolyML.pointerEq (c', c) then SOME v else find rest;
      val a = Array.sub (arr, 0);
    in
      (case find (Array.sub (a, slot (Array.length a) h k)) of
        SOME v => v
      | NONE =>
          let
            val v = f ();
            val n = Array.sub (count, 0);
            val a = Array.sub (arr, 0);
            val a =
              (*no more buckets than hashes spread over, and within what Poly/ML allows*)
              if n < 2 * Array.length a orelse Array.length a >= 2097152 then a
              else
                let
                  val m = 4 * Array.length a;
                  val a' = Array.array (m, []);
                  val _ = Array.app (List.app (fn e as (h', k', _, _) =>
                    let val i = slot m h' k' in Array.update (a', i, e :: Array.sub (a', i)) end)) a;
                in Array.update (arr, 0, a'); a' end;
            val i = slot (Array.length a) h k;
          in Array.update (a, i, (h, k, c, v) :: Array.sub (a, i)); Array.update (count, 0, n + 1); v end)
    end;
end;
\<close>
| type_constructor ptab \<rightharpoonup> (SML) "(_, _) PMemo.tab"
| constant PTab \<rightharpoonup> (SML) "(PMemo.new ())"
| constant pmemo \<rightharpoonup> (SML) "PMemo.memo"

fun cinst_m :: "(cexpr, cexpr) ptab \<Rightarrow> cexpr \<Rightarrow> cexpr \<Rightarrow> nat \<Rightarrow> cexpr" where
  "cinst_m T c a k = (case c of
      XBVar i \<Rightarrow> (if i < k then XBVar i else if i = k then a else XBVar (i - 1))
    | XApp ci f x \<Rightarrow> (if ci_lbr ci \<le> k then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xApp (cinst_m T f a k) (cinst_m T x a k)))
    | XLam ci A b \<Rightarrow> (if ci_lbr ci \<le> k then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xLam (cinst_m T A a k) (cinst_m T b a (Suc k))))
    | XPi ci A b \<Rightarrow> (if ci_lbr ci \<le> k then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xPi (cinst_m T A a k) (cinst_m T b a (Suc k))))
    | XLet ci A v b nd \<Rightarrow> (if ci_lbr ci \<le> k then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xLet (cinst_m T A a k) (cinst_m T v a k) (cinst_m T b a (Suc k)) nd))
    | XProj ci S i e \<Rightarrow> (if ci_lbr ci \<le> k then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xProj S i (cinst_m T e a k)))
    | _ \<Rightarrow> c)"

lemma cinst_m_eq: "cinst_m T c a k = cinst c a k"
proof (induction c arbitrary: k)
qed (subst cinst_m.simps, simp add: pmemo_def)+

lemma cinst_code [code]: "cinst c a k = cinst_m PTab c a k"
  by (rule cinst_m_eq[symmetric])

fun cabs_m :: "(cexpr, cexpr) ptab \<Rightarrow> cexpr \<Rightarrow> fvarId \<Rightarrow> nat \<Rightarrow> cexpr" where
  "cabs_m T c x k = (case c of
      XFVar y \<Rightarrow> (if y = x then XBVar k else c)
    | XApp ci f a \<Rightarrow> (if x \<notin> list.set (ci_fvl ci) then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xApp (cabs_m T f x k) (cabs_m T a x k)))
    | XLam ci A b \<Rightarrow> (if x \<notin> list.set (ci_fvl ci) then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xLam (cabs_m T A x k) (cabs_m T b x (Suc k))))
    | XPi ci A b \<Rightarrow> (if x \<notin> list.set (ci_fvl ci) then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xPi (cabs_m T A x k) (cabs_m T b x (Suc k))))
    | XLet ci A v b nd \<Rightarrow> (if x \<notin> list.set (ci_fvl ci) then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xLet (cabs_m T A x k) (cabs_m T v x k) (cabs_m T b x (Suc k)) nd))
    | XProj ci S i e \<Rightarrow> (if x \<notin> list.set (ci_fvl ci) then c else
        pmemo T (ci_hash ci) (integer_of_nat k) c (\<lambda>_. xProj S i (cabs_m T e x k)))
    | _ \<Rightarrow> c)"

lemma cabs_m_eq: "cabs_m T c x k = cabs c x k"
proof (induction c arbitrary: k)
qed (subst cabs_m.simps, simp add: pmemo_def)+

lemma cabs_code [code]: "cabs c x k = cabs_m PTab c x k"
  by (rule cabs_m_eq[symmetric])

end

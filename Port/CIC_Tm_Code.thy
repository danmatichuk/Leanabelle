theory CIC_Tm_Code
  imports CIC_Base.CIC_SRun "HOL-Library.RBT_Mapping"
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

subsection \<open>The arithmetic of the hashes\<close>

text \<open>
  The hashes are reduced modulo \<open>1000003\<close> at every node. \<open>mod\<close> on \<open>integer\<close> is generated through
  \<open>divmod_integer\<close>, which looks at the signs, takes absolute values and builds a pair for every
  reduction. \<open>hmod\<close> is the same reduction by a fixed positive modulus; the target language's
  \<open>IntInf.mod\<close> rounds down as \<open>mod\<close> does, so it is that function directly.
\<close>
definition hmod :: "integer \<Rightarrow> integer" where
  "hmod x = x mod 1000003"

code_printing
  constant hmod \<rightharpoonup> (SML) "(fn x => IntInf.mod (x, 1000003))"

lemma xcons_code [code]:
  "xApp f a = XApp (CInfo (hmod (chash f * 31 + chash a * 17 + 11))
     (umerge (cfvl f) (cfvl a)) (max (cmfv f) (cmfv a)) (max (clbr f) (clbr a))) f a"
  "xLam A b = XLam (CInfo (hmod (chash A * 37 + chash b * 19 + 13))
     (umerge (cfvl A) (cfvl b)) (max (cmfv A) (cmfv b)) (max (clbr A) (clbr b - 1))) A b"
  "xPi A b = XPi (CInfo (hmod (chash A * 41 + chash b * 23 + 17))
     (umerge (cfvl A) (cfvl b)) (max (cmfv A) (cmfv b)) (max (clbr A) (clbr b - 1))) A b"
  "xLet A v b nd = XLet (CInfo (hmod (chash A * 43 + chash v * 29 + chash b * 3 + (if nd then 20 else 19)))
     (umerge (cfvl A) (umerge (cfvl v) (cfvl b))) (max (cmfv A) (max (cmfv v) (cmfv b)))
     (max (clbr A) (max (clbr v) (clbr b - 1)))) A v b nd"
  "xProj S i e = XProj (CInfo (hmod (chash e * 47 + integer_of_nat i + 29))
     (cfvl e) (cmfv e) (clbr e)) S i e"
  unfolding hmod_def by (simp_all add: xcons_defs)

lemma hash_level_code [code]:
  "hash_level level.Zero = 1"
  "hash_level (level.Succ l) = hmod (hash_level l * 3 + 2)"
  "hash_level (level.Max a b) = hmod (hash_level a * 5 + hash_level b * 7 + 3)"
  "hash_level (level.IMax a b) = hmod (hash_level a * 11 + hash_level b * 13 + 5)"
  "hash_level (level.Param p) = hash_name p"
  unfolding hmod_def by simp_all

lemma hash_full_code [code]:
  "hash_full (BVar i) = 1 + integer_of_nat i"
  "hash_full (FVar x) = 2 + 7 * integer_of_nat x"
  "hash_full (Sort l) = hmod (3 + hash_level l * 7)"
  "hash_full (Const c us) = hmod (5 + hash_name c + fold (\<lambda>u h. hmod (h * 17 + hash_level u)) us 0)"
  "hash_full (App f a) = hmod (hash_full f * 31 + hash_full a * 17 + 11)"
  "hash_full (Lam A b) = hmod (hash_full A * 37 + hash_full b * 19 + 13)"
  "hash_full (ForallE A b) = hmod (hash_full A * 41 + hash_full b * 23 + 17)"
  "hash_full (LetE A v b nd) =
     hmod (hash_full A * 43 + hash_full v * 29 + hash_full b * 3 + (if nd then 20 else 19))"
  "hash_full (Lit lt) = (case lt of
     literal.Nat n \<Rightarrow> hmod (integer_of_nat n * 13 + 23)
   | literal.String s \<Rightarrow> 27 + fold (\<lambda>ch h. hmod (h * 31 + integer_of_nat (of_char ch))) s 7)"
  "hash_full (Proj S i e) = hmod (hash_full e * 47 + integer_of_nat i + 29)"
  unfolding hmod_def by simp_all

lemma hash_tctx_code [code]:
  "hash_tctx \<Gamma> = fold (\<lambda>x h. (case Mapping.lookup (cmap \<Gamma>) x of
       Some A \<Rightarrow> hmod (h * 31 + integer_of_nat x * 7 + hash_tm A)
     | None \<Rightarrow> h))
     (Mapping.ordered_keys (cmap \<Gamma>)) (integer_of_nat (cbound \<Gamma>) + 1)"
  unfolding hmod_def by (simp add: hash_tctx_def)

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

text \<open>Equality of representations has its code below (\<open>ceq_m\<close>), once the tables are there.\<close>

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

text \<open>Substitution for free variables: a subterm without free variables is returned as it is.\<close>
primrec csubst :: "(fvarId \<Rightarrow> cexpr option) \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "csubst s (XBVar i) = XBVar i"
| "csubst s (XFVar x) = (case s x of Some a \<Rightarrow> a | None \<Rightarrow> XFVar x)"
| "csubst s (XSort l) = XSort l"
| "csubst s (XConst c us) = XConst c us"
| "csubst s (XApp ci f a) = (if ci_fvl ci = [] then XApp ci f a else xApp (csubst s f) (csubst s a))"
| "csubst s (XLam ci A b) = (if ci_fvl ci = [] then XLam ci A b else xLam (csubst s A) (csubst s b))"
| "csubst s (XPi ci A b) = (if ci_fvl ci = [] then XPi ci A b else xPi (csubst s A) (csubst s b))"
| "csubst s (XLet ci A v b nd) =
     (if ci_fvl ci = [] then XLet ci A v b nd else xLet (csubst s A) (csubst s v) (csubst s b) nd)"
| "csubst s (XLit l) = XLit l"
| "csubst s (XProj ci S i e) = (if ci_fvl ci = [] then XProj ci S i e else xProj S i (csubst s e))"

lemma substM_nofvl: "fvl e = [] \<Longrightarrow> substM s e = e"
  by (rule substM_fresh) (simp flip: set_fvl)

lemma csubst_cache: "csubst (\<lambda>x. map_option cache (s x)) (cache e) = cache (substM s e)"
proof (induction e)
  case (FVar x) show ?case by (cases "s x") simp_all
next
  case (App f a) show ?case
  proof (cases "fvl (App f a) = []")
    case True with substM_nofvl[OF True, of s] show ?thesis by (simp add: xApp_def fvl_simps)
  qed (use App in \<open>simp_all add: xApp_def fvl_simps\<close>)
next
  case (Lam A b) show ?case
  proof (cases "fvl (Lam A b) = []")
    case True with substM_nofvl[OF True, of s] show ?thesis by (simp add: xLam_def fvl_simps)
  qed (use Lam in \<open>simp_all add: xLam_def fvl_simps\<close>)
next
  case (ForallE A b) show ?case
  proof (cases "fvl (ForallE A b) = []")
    case True with substM_nofvl[OF True, of s] show ?thesis by (simp add: xPi_def fvl_simps)
  qed (use ForallE in \<open>simp_all add: xPi_def fvl_simps\<close>)
next
  case (LetE A v b nd) show ?case
  proof (cases "fvl (LetE A v b nd) = []")
    case True with substM_nofvl[OF True, of s] show ?thesis by (simp add: xLet_def fvl_simps)
  qed (use LetE in \<open>simp_all add: xLet_def fvl_simps\<close>)
next
  case (Proj S i e) show ?case
  proof (cases "fvl (Proj S i e) = []")
    case True with substM_nofvl[OF True, of s] show ?thesis by (simp add: xProj_def fvl_simps)
  qed (use Proj in \<open>simp_all add: xProj_def fvl_simps\<close>)
qed simp_all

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

lemma csubst_valid:
  assumes s: "\<And>x a. s x = Some a \<Longrightarrow> valid a \<and> lcAt 0 (erase a)" and c: "valid c"
  shows "csubst s c = cache (substM (\<lambda>x. map_option erase (s x)) (erase c))"
proof -
  have "s = (\<lambda>x. map_option cache (map_option erase (s x)))"
  proof
    fix x show "s x = map_option cache (map_option erase (s x))"
      using s[of x] by (cases "s x") (simp_all add: valid_def)
  qed
  moreover from c have "c = cache (erase c)" by (simp add: valid_def)
  ultimately show ?thesis by (metis csubst_cache)
qed

lift_definition tsubst_c :: "(fvarId \<Rightarrow> tm option) \<Rightarrow> tm \<Rightarrow> tm" is csubst
proof goal_cases
  case (1 s c)
  then have s: "\<And>x a. s x = Some a \<Longrightarrow> valid a \<and> lcAt 0 (erase a)"
    and c: "valid c \<and> lcAt 0 (erase c)"
    by (auto simp: option.pred_set)
  have cl: "closedS (\<lambda>x. map_option erase (s x))"
    using s by (auto simp: closedS_def)
  show ?case
    using csubst_valid[OF s] c lcAt_substM[OF cl] by simp
qed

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

lemma tsubst_code [code]: "tsubst s t = tsubst_c s t"
proof (rule tm_eqI)
  have "csubst (\<lambda>x. map_option ctm (s x)) (ctm t) =
      cache (substM (\<lambda>x. map_option Rep_tm (s x)) (Rep_tm t))"
    using csubst_cache[of "\<lambda>x. map_option Rep_tm (s x)" "Rep_tm t"]
    by (simp add: ctm_def[abs_def] option.map_comp comp_def)
  then show "Rep_tm (tsubst s t) = erase (ctm (tsubst_c s t))"
    by (simp add: tsubst_c.rep_eq tsubst.rep_eq map_fun_def comp_def)
qed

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

text \<open>Where the code below reports the nodes that a substitution built (set by \<open>Lean_Debug\<close>).\<close>
ML \<open>
structure Lean_Built =
struct
  val hook = Unsynchronized.ref (fn (_: string) => fn (_: int) => ());
  (*how to empty the tables that outlast an evaluation (PMemo.memo_eq); the loader does at the
    end of a module (clear), so that a saved heap has none of their entries*)
  val clears = Synchronized.var "Lean_Built.clears" ([]: (unit -> unit) list);
  fun clear () = List.app (fn f => f ()) (Synchronized.value clears);
end;
\<close>

definition pmemo :: "('a, 'v) ptab \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> 'a \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "pmemo T h k c f = f ()"

code_printing
  code_module PMemo \<rightharpoonup> (SML) \<open>
structure PMemo =
struct
  (*one-element arrays as mutable cells: the buckets of (hash, depth, node, value), and the
    number of entries*)
  type ('a, 'v) tab =
    {arr: (IntInf.int * IntInf.int * 'a * 'v) list array array, count: int array, ticks: int array};
  (*a table starts with few buckets: one is made for every comparison of terms that are not the
    same object, and most of these need none or few*)
  fun new () : ('a, 'v) tab =
    {arr = Array.array (1, Array.array (2, [])), count = Array.array (1, 0), ticks = Array.array (1, 0)};
  fun slot n h k = IntInf.toInt (IntInf.mod (h * 31 + k, IntInf.fromInt n));
  (*A bucket keeps its newest entries only, and only those are looked at: copies of one subterm
    that are distinct objects have the same hash and would fill one bucket, to be scanned by
    pointer at every lookup (Mathlib's instance terms have many). The table only saves work, so
    a node that is not found is simply done again.*)
  val bucket_max = 8;
  fun memo_gen (same: 'a * 'a -> bool) ({arr, count, ...}: ('a, 'v) tab) (h: IntInf.int) (k: IntInf.int)
      (c: 'a) (f: unit -> 'v) : 'v =
    let
      fun find _ [] = NONE
        | find 0 _ = NONE
        | find j ((h', k', c', v) :: rest) =
            if h' = h andalso k' = k andalso same (c', c) then SOME v
            else find (j - 1) rest;
      val a = Array.sub (arr, 0);
    in
      (case find bucket_max (Array.sub (a, slot (Array.length a) h k)) of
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
            val b = (h, k, c, v) :: Array.sub (a, i);
          in
            Array.update (a, i, List.take (b, Int.min (bucket_max, length b)));
            Array.update (count, 0, n + 1); v
          end)
    end;
  fun memo tab = memo_gen PolyML.pointerEq tab;
  (*for Lean_Debug: f () made the entries of the table, which are the nodes that it built anew;
    they are reported under the label*)
  fun built (l: string) ({count, ...}: ('a, 'v) tab) (f: unit -> 'w) : 'w =
    let val v = f () in (! Lean_Built.hook) l (Array.sub (count, 0)); v end;
  (*A table that is not made for one call but kept (the instances at universe levels, linst_tab):
    for a node by pointer with something that is compared by equality. It is emptied past
    keep_max entries, and by the loader (Lean_Built.clear), with which its first use registers
    it. Several evaluations may use it at once: an entry is a tuple that is never changed, and a
    bucket or the table is replaced by one assignment, so that at worst an entry is lost.*)
  val keep_max = 100000;
  fun clear ({arr, count, ...}: ('a, 'v) tab) =
    (Array.update (arr, 0, Array.array (64, [])); Array.update (count, 0, 0));
  fun memo_eq (tab as {count, ticks, ...}: ('a * ''u, 'v) tab) (h: IntInf.int) (c: 'a) (u: ''u)
      (f: unit -> 'v) : 'v =
    (if Array.sub (ticks, 0) = 0 then
       (Array.update (ticks, 0, 1);
        Synchronized.change Lean_Built.clears (cons (fn () => clear tab)))
     else ();
     if Array.sub (count, 0) > keep_max then clear tab else ();
     memo_gen (fn ((c', u'), (c, u)) => PolyML.pointerEq (c', c) andalso u' = u) tab h 0 (c, u) f);
  (*for a pair of nodes, each by pointer*)
  fun memo2 (tab: ('a * 'a, 'v) tab) (h: IntInf.int) (a: 'a) (b: 'a) (f: unit -> 'v) : 'v =
    memo_gen (fn ((a', b'), (a, b)) => PolyML.pointerEq (a', a) andalso PolyML.pointerEq (b', b))
      tab h 0 (a, b) f;
  (*the first of two ways to the same value for the first uses of a table, the second after that:
    a walk that turns out long goes on with the table*)
  val plain_max = 20000;
  fun choose ({ticks, ...}: ('a, 'v) tab) (f: unit -> 'w) (g: unit -> 'w) : 'w =
    let val n = Array.sub (ticks, 0) in
      if n < plain_max then (Array.update (ticks, 0, n + 1); f ()) else g ()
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

section \<open>Equality that follows the sharing\<close>

text \<open>
  Equality of representations was ML's structural equality, which takes a term to be equal to
  itself at once. But equal terms need not be the same object: two requests instantiate the same
  body, each with a table of its own, and get two copies. Each copy shares its subterms, and
  structural equality walks two such copies as trees, a shared pair of subterms once for every
  path to it. The cache of the requests compares its keys so at every lookup that finds its
  request, and for the proofs with much sharing nearly all of the time went there
  (\<open>CategoryTheory.Limits.colimitLimitToLimitColimit_surjective\<close>: 119 of 150 seconds).

  Here a comparison remembers the pairs of compound nodes that it found equal or not (by their
  pointers, in a table made for it), so that a pair is compared once; a node is equal to itself
  at once, and nodes with different data (the hash first) are different without a walk. In the
  logic \<open>ceq_m T a b\<close> is \<open>a = b\<close>, \<open>pmemo2 T h a b f\<close> is \<open>f ()\<close>, and \<open>cptr_or a b f\<close> is
  \<open>a = b \<or> f ()\<close>. The code of \<open>cptr_or\<close> asks whether \<open>a\<close> and \<open>b\<close> are the same object instead of
  whether they are equal: that is the same value wherever \<open>f ()\<close> holds for equal terms that are
  not the same object, as it does in its two uses here, where \<open>f ()\<close> is \<open>a = b\<close>.
\<close>
definition pmemo2 :: "('a \<times> 'a, 'v) ptab \<Rightarrow> integer \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "pmemo2 T h a b f = f ()"

definition cptr_or :: "cexpr \<Rightarrow> cexpr \<Rightarrow> (unit \<Rightarrow> bool) \<Rightarrow> bool" where
  "cptr_or a b f \<longleftrightarrow> a = b \<or> f ()"

text \<open>
  Most comparisons are of small terms, or of terms that share little, and a lookup for every pair
  of nodes costs more there than it saves (the proofs by evaluation of
  \<open>New.Exchange.GridParameters\<close> took a quarter longer with it). So a comparison walks plainly
  at first and looks pairs up only once it has seen many nodes: \<open>pchoose T f g\<close> is \<open>f ()\<close> in the
  logic, and \<open>g ()\<close> in the code after the first uses of \<open>T\<close>, where it is used with two ways to
  the same value.
\<close>
definition pchoose :: "('a, 'v) ptab \<Rightarrow> (unit \<Rightarrow> 'w) \<Rightarrow> (unit \<Rightarrow> 'w) \<Rightarrow> 'w" where
  "pchoose T f g = f ()"

code_printing
  constant pmemo2 \<rightharpoonup> (SML) "PMemo.memo2"
| constant pchoose \<rightharpoonup> (SML) "PMemo.choose"
| constant cptr_or \<rightharpoonup> (SML) "(fn a => fn b => fn f => PolyML.pointerEq (a, b) orelse f ())"

text \<open>What is kept at a node has no terms in it: ML's equality compares it as the logic does.\<close>
code_printing constant "HOL.equal :: cinfo \<Rightarrow> cinfo \<Rightarrow> bool" \<rightharpoonup> (SML) infixl 6 "="

definition ceq_m :: "(cexpr \<times> cexpr, bool) ptab \<Rightarrow> cexpr \<Rightarrow> cexpr \<Rightarrow> bool" where
  "ceq_m T a b \<longleftrightarrow> a = b"

lemma ceq_m_code [code]:
  "ceq_m T a b = cptr_or a b (\<lambda>_. case a of
      XBVar i \<Rightarrow> (case b of XBVar j \<Rightarrow> i = j | _ \<Rightarrow> False)
    | XFVar x \<Rightarrow> (case b of XFVar y \<Rightarrow> x = y | _ \<Rightarrow> False)
    | XSort l \<Rightarrow> (case b of XSort l' \<Rightarrow> l = l' | _ \<Rightarrow> False)
    | XConst c us \<Rightarrow> (case b of XConst c' us' \<Rightarrow> c = c' \<and> us = us' | _ \<Rightarrow> False)
    | XLit l \<Rightarrow> (case b of XLit l' \<Rightarrow> l = l' | _ \<Rightarrow> False)
    | XApp i f x \<Rightarrow> (case b of
          XApp j g y \<Rightarrow> i = j \<and>
            pchoose T (\<lambda>_. ceq_m T f g \<and> ceq_m T x y)
              (\<lambda>_. pmemo2 T (ci_hash i) a b (\<lambda>_. ceq_m T f g \<and> ceq_m T x y))
        | _ \<Rightarrow> False)
    | XLam i A c \<Rightarrow> (case b of
          XLam j B e \<Rightarrow> i = j \<and>
            pchoose T (\<lambda>_. ceq_m T A B \<and> ceq_m T c e)
              (\<lambda>_. pmemo2 T (ci_hash i) a b (\<lambda>_. ceq_m T A B \<and> ceq_m T c e))
        | _ \<Rightarrow> False)
    | XPi i A c \<Rightarrow> (case b of
          XPi j B e \<Rightarrow> i = j \<and>
            pchoose T (\<lambda>_. ceq_m T A B \<and> ceq_m T c e)
              (\<lambda>_. pmemo2 T (ci_hash i) a b (\<lambda>_. ceq_m T A B \<and> ceq_m T c e))
        | _ \<Rightarrow> False)
    | XLet i A v c nd \<Rightarrow> (case b of
          XLet j B w e nd' \<Rightarrow> i = j \<and> nd = nd' \<and>
            pchoose T (\<lambda>_. ceq_m T A B \<and> ceq_m T v w \<and> ceq_m T c e)
              (\<lambda>_. pmemo2 T (ci_hash i) a b (\<lambda>_. ceq_m T A B \<and> ceq_m T v w \<and> ceq_m T c e))
        | _ \<Rightarrow> False)
    | XProj i S k e \<Rightarrow> (case b of
          XProj j S' k' e' \<Rightarrow> i = j \<and> S = S' \<and> k = k' \<and> ceq_m T e e'
        | _ \<Rightarrow> False))"
  by (cases a; cases b) (auto simp: ceq_m_def cptr_or_def pmemo2_def pchoose_def)

lemma equal_cexpr_code [code]: "HOL.equal a b = ceq_m PTab a b"
  by (simp add: equal_eq ceq_m_def)

lemma cinst_m_eq: "cinst_m T c a k = cinst c a k"
proof (induction c arbitrary: k)
qed (subst cinst_m.simps, simp add: pmemo_def)+

text \<open>
  For \<open>Lean_Debug\<close>: \<open>pbuilt l T f\<close> is \<open>f ()\<close>; its code reports the nodes that \<open>f ()\<close> built (the
  entries it made in \<open>T\<close>) under the label \<open>l\<close>. A variable for the bound variable is the
  opening of a binder, a term for it a \<open>\<beta>\<close>-reduction.
\<close>
definition pbuilt :: "String.literal \<Rightarrow> ('a, 'v) ptab \<Rightarrow> (unit \<Rightarrow> 'w) \<Rightarrow> 'w" where
  "pbuilt l T f = f ()"

code_printing constant pbuilt \<rightharpoonup> (SML) "PMemo.built"

lemma cinst_code [code]:
  "cinst c a k = (let T = PTab in
     pbuilt (case a of XFVar x \<Rightarrow> STR ''opening a binder'' | _ \<Rightarrow> STR ''beta'') T (\<lambda>_. cinst_m T c a k))"
  unfolding pbuilt_def Let_def by (rule cinst_m_eq[symmetric])

text \<open>
  The same for instantiating universe parameters (\<open>cinstL\<close>), which every unfolding of a
  definition does to its value: without it, an instance whose value shares much (a structure built
  from other instances) is unfolded into a tree of fresh nodes. It does not depend on a depth.
\<close>
fun cinstL_m :: "(cexpr, cexpr) ptab \<Rightarrow> name list \<Rightarrow> level list \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "cinstL_m T ps us c = (case c of
      XSort l \<Rightarrow> XSort (substL (inst_params ps us) l)
    | XConst cn ls \<Rightarrow> XConst cn (map (substL (inst_params ps us)) ls)
    | XApp ci f x \<Rightarrow>
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xApp (cinstL_m T ps us f) (cinstL_m T ps us x))
    | XLam ci A b \<Rightarrow>
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xLam (cinstL_m T ps us A) (cinstL_m T ps us b))
    | XPi ci A b \<Rightarrow>
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xPi (cinstL_m T ps us A) (cinstL_m T ps us b))
    | XLet ci A v b nd \<Rightarrow>
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xLet (cinstL_m T ps us A) (cinstL_m T ps us v) (cinstL_m T ps us b) nd)
    | XProj ci S i e \<Rightarrow>
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xProj S i (cinstL_m T ps us e))
    | _ \<Rightarrow> c)"

lemma cinstL_m_eq: "cinstL_m T ps us c = cinstL ps us c"
proof (induction c)
qed (subst cinstL_m.simps, simp add: pmemo_def)+

text \<open>
  The type and the value of a constant are instantiated at the levels of every one of its uses:
  measured on four proofs, two fifths to a half of all the nodes that substitutions built were
  built so (25 to 53 million in 150 seconds), the same instances again and again, each a new
  copy that nothing recognises as the one before. An instance is therefore kept, for the term as
  an object and the levels (\<open>pmemoE\<close>, in the logic \<open>f ()\<close>; the table \<open>linst_tab\<close> is one for all
  evaluations): the next use of the constant at these levels gets the same object.
\<close>
definition pmemoE :: "('a \<times> 'u, 'v) ptab \<Rightarrow> integer \<Rightarrow> 'a \<Rightarrow> 'u \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "pmemoE T h c u f = f ()"

code_printing constant pmemoE \<rightharpoonup> (SML) "PMemo.memo'_eq"

definition linst_tab :: "(cexpr \<times> name list \<times> level list, cexpr) ptab" where
  "linst_tab = PTab"

definition cinstL_run :: "name list \<Rightarrow> level list \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "cinstL_run ps us c = (let T = PTab in pbuilt STR ''level parameters'' T (\<lambda>_. cinstL_m T ps us c))"

lemma cinstL_run_eq: "cinstL_run ps us c = cinstL ps us c"
  unfolding cinstL_run_def pbuilt_def Let_def by (rule cinstL_m_eq)

lemma cinstL_code [code]:
  "cinstL ps us c = (case c of
      XApp i f a \<Rightarrow> pmemoE linst_tab (ci_hash i) c (ps, us) (\<lambda>_. cinstL_run ps us c)
    | XLam i A b \<Rightarrow> pmemoE linst_tab (ci_hash i) c (ps, us) (\<lambda>_. cinstL_run ps us c)
    | XPi i A b \<Rightarrow> pmemoE linst_tab (ci_hash i) c (ps, us) (\<lambda>_. cinstL_run ps us c)
    | XLet i A v b nd \<Rightarrow> pmemoE linst_tab (ci_hash i) c (ps, us) (\<lambda>_. cinstL_run ps us c)
    | XProj i S k e \<Rightarrow> pmemoE linst_tab (ci_hash i) c (ps, us) (\<lambda>_. cinstL_run ps us c)
    | _ \<Rightarrow> cinstL_run ps us c)"
  by (cases c; simp only: cexpr.case pmemoE_def cinstL_run_eq)

text \<open>
  The same for substituting for free variables (\<open>csubst\<close>), which a projection of a recorded
  definition (\<open>s_proj_lit\<close>) does to a field: the fields of an instance whose \<open>let\<close>s are replaced
  share much. A subterm without free variables is still returned as it is.
\<close>
fun csubst_m :: "(cexpr, cexpr) ptab \<Rightarrow> (fvarId \<Rightarrow> cexpr option) \<Rightarrow> cexpr \<Rightarrow> cexpr" where
  "csubst_m T s c = (case c of
      XFVar x \<Rightarrow> (case s x of Some a \<Rightarrow> a | None \<Rightarrow> XFVar x)
    | XApp ci f x \<Rightarrow> if ci_fvl ci = [] then c else
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xApp (csubst_m T s f) (csubst_m T s x))
    | XLam ci A b \<Rightarrow> if ci_fvl ci = [] then c else
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xLam (csubst_m T s A) (csubst_m T s b))
    | XPi ci A b \<Rightarrow> if ci_fvl ci = [] then c else
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xPi (csubst_m T s A) (csubst_m T s b))
    | XLet ci A v b nd \<Rightarrow> if ci_fvl ci = [] then c else
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xLet (csubst_m T s A) (csubst_m T s v) (csubst_m T s b) nd)
    | XProj ci S i e \<Rightarrow> if ci_fvl ci = [] then c else
        pmemo T (ci_hash ci) 0 c (\<lambda>_. xProj S i (csubst_m T s e))
    | _ \<Rightarrow> c)"

lemma csubst_m_eq: "csubst_m T s c = csubst s c"
proof (induction c)
qed (subst csubst_m.simps, simp add: pmemo_def)+

lemma csubst_code [code]:
  "csubst s c = (let T = PTab in pbuilt STR ''substitution of variables'' T (\<lambda>_. csubst_m T s c))"
  unfolding pbuilt_def Let_def by (rule csubst_m_eq[symmetric])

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

lemma cabs_code [code]:
  "cabs c x k = (let T = PTab in pbuilt STR ''closing a binder'' T (\<lambda>_. cabs_m T c x k))"
  unfolding pbuilt_def Let_def by (rule cabs_m_eq[symmetric])

section \<open>Restricting the context of a request\<close>

text \<open>
  Every request is restricted to the part of its context that it needs (\<open>req_norm\<close>, \<open>s_step\<close>).
  As defined, that sorts the free variables of the request anew, filters the whole table of the
  context (by inserting what is kept, one by one, into a new table), and compares the sets of the
  keys of both. In code: the free variables come from the lists kept at the nodes; whether a
  context keeps all of its variables (\<open>ctx_fast\<close>) is decided by counting, and then only its
  bound can have changed.

  The tables are search trees, and the cache compares requests, contexts included, as they are
  represented: two contexts with the same entries must be the same tree, or their requests are
  not found in the cache. Filtering by inserting in the order of the keys gives one tree for the
  same entries; so does making the tree from the ordered entries at once (\<open>rbt_sorted_of\<close>),
  which takes linear time. A restricted context is always made that way, also when it keeps
  everything (\<open>ctx_canon\<close>).
\<close>
context includes rbt.lifting
begin

lift_definition rbt_sorted_of :: "('a::linorder \<times> 'b) list \<Rightarrow> ('a, 'b) rbt" is
  "\<lambda>kvs. if sorted (map fst kvs) \<and> distinct (map fst kvs) then rbtreeify kvs else RBT_Impl.Empty"
  by (auto simp: is_rbt_rbtreeify)

lemma lookup_rbt_sorted_of:
  "sorted (map fst kvs) \<Longrightarrow> distinct (map fst kvs) \<Longrightarrow> RBT.lookup (rbt_sorted_of kvs) = map_of kvs"
  by transfer (simp add: rbt_lookup_rbtreeify)

lemma entries_sorted_distinct:
  "sorted (map fst (RBT.entries t)) \<and> distinct (map fst (RBT.entries t))"
  by transfer (simp add: is_rbt_def RBT_Impl.rbt_sorted_entries RBT_Impl.distinct_entries)

end

lemma map_of_filter_keys:
  "map_of (filter (\<lambda>(x, _). x \<in> S) kvs) y = (if y \<in> S then map_of kvs y else None)"
  by (induction kvs) auto

definition ctx_canon :: "(fvarId, tm) mapping \<Rightarrow> (fvarId, tm) mapping" where
  "ctx_canon m = m"

lemma ctx_canon_code [code]:
  "ctx_canon (RBT_Mapping.Mapping t) = RBT_Mapping.Mapping (rbt_sorted_of (RBT.entries t))"
  by (rule mapping_eqI)
    (simp add: ctx_canon_def lookup_rbt_sorted_of entries_sorted_distinct)

definition ctx_sub :: "fvarId list \<Rightarrow> (fvarId, tm) mapping \<Rightarrow> (fvarId, tm) mapping" where
  "ctx_sub K m = Mapping.filter (\<lambda>x _. x \<in> list.set K) m"

lemma ctx_sub_code [code]:
  "ctx_sub K (RBT_Mapping.Mapping t) =
     RBT_Mapping.Mapping (rbt_sorted_of (filter (\<lambda>(x, _). x \<in> list.set K) (RBT.entries t)))"
proof (rule mapping_eqI)
  fix y
  have s: "sorted (map fst (filter (\<lambda>(x, _). x \<in> list.set K) (RBT.entries t)))"
    and d: "distinct (map fst (filter (\<lambda>(x, _). x \<in> list.set K) (RBT.entries t)))"
    using entries_sorted_distinct[of t]
    by (auto simp: sorted_filter distinct_map_filter case_prod_beta)
  show "Mapping.lookup (ctx_sub K (RBT_Mapping.Mapping t)) y =
      Mapping.lookup (RBT_Mapping.Mapping (rbt_sorted_of (filter (\<lambda>(x, _). x \<in> list.set K) (RBT.entries t)))) y"
    by (simp add: ctx_sub_def lookup_rbt_sorted_of[OF s d] map_of_filter_keys Mapping.lookup_filter
        split: option.splits)
qed
fun req_fvl :: "req \<Rightarrow> fvarId list" where
  "req_fvl (RInfer _ e) = tfvl e"
| "req_fvl (RSort _ T) = tfvl T"
| "req_fvl (RDefeq _ a b) = umerge (tfvl a) (tfvl b)"
| "req_fvl (RWhnf _ _ e) = tfvl e"
| "req_fvl (RNat _ e) = tfvl e"

lemma req_fvl: "sorted_list_of_set (req_fvs r) = req_fvl r"
  by (cases r) (simp_all add: tfvl_def umerge_sorted_list_of_set tfvs.rep_eq)

lemma closeL_mem: "y \<in> list.set (closeL f nb todo acc) \<Longrightarrow> y \<in> list.set acc \<or> nb y \<noteq> None"
  by (induction f nb todo acc rule: closeL.induct) (auto split: option.splits if_splits)

lemma closeL_sub: "list.set (closeL f nb todo acc) \<subseteq> list.set acc \<union> {x. nb x \<noteq> None}"
  using closeL_mem by blast

lemma closeL_distinct: "distinct acc \<Longrightarrow> distinct (closeL f nb todo acc)"
  by (induction f nb todo acc rule: closeL.induct) (auto split: option.splits)

lemma closeL_keys:
  "list.set (closeL f (\<lambda>x. map_option g (Mapping.lookup m x)) L []) \<subseteq> Mapping.keys m"
  using closeL_sub[of f "\<lambda>x. map_option g (Mapping.lookup m x)" L "[]"]
  by (auto simp: keys_dom_lookup)

lemma closeL_dist: "distinct (closeL f nb L [])"
  by (rule closeL_distinct) simp

definition ctx_fast :: "fvarId list \<Rightarrow> (fvarId, tm) mapping \<Rightarrow> bool" where
  "ctx_fast K m \<longleftrightarrow> length K = Mapping.size m \<and> (K = [] \<longrightarrow> Mapping.is_empty m)"

lemma ctx_fast_iff:
  assumes d: "distinct K" and s: "list.set K \<subseteq> Mapping.keys m"
  shows "ctx_fast K m \<longleftrightarrow> Mapping.keys m \<subseteq> list.set K"
proof
  assume f: "ctx_fast K m"
  show "Mapping.keys m \<subseteq> list.set K"
  proof (cases "K = []")
    case True
    with f show ?thesis by (simp add: ctx_fast_def Mapping.is_empty_def)
  next
    case False
    from f have sz1: "Mapping.size m = length K" by (simp add: ctx_fast_def)
    from False have "length K > 0" by simp
    with sz1 have fin: "finite (Mapping.keys m)" and c: "card (Mapping.keys m) = length K"
      by (auto simp: Mapping.size_def split: if_splits)
    from d have "card (list.set K) = length K" by (simp add: distinct_card)
    with c have "list.set K = Mapping.keys m" using card_subset_eq[OF fin s] by simp
    then show ?thesis by simp
  qed
next
  assume "Mapping.keys m \<subseteq> list.set K"
  with s have e: "Mapping.keys m = list.set K" by blast
  with d have "Mapping.size m = length K" by (simp add: Mapping.size_def distinct_card)
  moreover have "K = [] \<Longrightarrow> Mapping.is_empty m" using e by (simp add: Mapping.is_empty_def)
  ultimately show "ctx_fast K m" by (simp add: ctx_fast_def)
qed

lemma ctx_fast_filter:
  assumes "ctx_fast K m" "distinct K" "list.set K \<subseteq> Mapping.keys m"
  shows "Mapping.filter (\<lambda>x _. x \<in> list.set K) m = m"
proof (rule mapping_eqI)
  fix x
  from assms have k: "Mapping.keys m \<subseteq> list.set K" by (simp add: ctx_fast_iff)
  show "Mapping.lookup (Mapping.filter (\<lambda>x _. x \<in> list.set K) m) x = Mapping.lookup m x"
    using k by (cases "Mapping.lookup m x") (auto simp: Mapping.lookup_filter keys_dom_lookup)
qed

definition restrictL :: "tctx \<Rightarrow> fvarId list \<Rightarrow> tctx" where
  "restrictL \<Gamma> L = (let m = cmap \<Gamma>; K = closeL (cbound \<Gamma>) (\<lambda>x. map_option tfvl (Mapping.lookup m x)) L [] in
     Ctx (if ctx_fast K m then ctx_canon m else ctx_sub K m) (rbound m K))"

lemma restrict_code [code]: "restrict \<Gamma> S = restrictL \<Gamma> (sorted_list_of_set S)"
  by (simp add: restrict_def restrictL_def Let_def ctx_sub_def ctx_canon_def ctx_fast_filter closeL_keys closeL_dist)

lemma req_norm_code [code]: "req_norm r = req_with (restrictL (req_ctx r) (req_fvl r)) r"
  by (simp add: req_norm_def restrict_code req_fvl)

lemma s_step_K:
  assumes r: "restrict (req_ctx r) (req_fvs r) = Ctx (Mapping.filter (\<lambda>x _. x \<in> list.set K) (cmap (req_ctx r))) b"
    and d: "distinct K" and s: "list.set K \<subseteq> Mapping.keys (cmap (req_ctx r))"
  shows "s_step C k r =
    (if ctx_fast K (cmap (req_ctx r))
     then (if b \<noteq> cbound (req_ctx r) then k (req_with (Ctx (ctx_canon (cmap (req_ctx r))) b) r) else s_dispatch C k r)
     else k (req_with (Ctx (ctx_sub K (cmap (req_ctx r))) b) r))"
proof (cases "ctx_fast K (cmap (req_ctx r))")
  case True
  then have "Mapping.filter (\<lambda>x _. x \<in> list.set K) (cmap (req_ctx r)) = cmap (req_ctx r)"
    using ctx_fast_filter d s by blast
  with True r show ?thesis by (simp add: s_step_def shrinks_def Let_def ctx_canon_def)
next
  case False
  have kf: "Mapping.keys (Mapping.filter (\<lambda>x _. x \<in> list.set K) (cmap (req_ctx r))) =
      Mapping.keys (cmap (req_ctx r)) \<inter> list.set K"
    by (auto simp: keys_dom_lookup Mapping.lookup_filter split: option.splits if_splits)
  from False ctx_fast_iff[OF d s] have "\<not> Mapping.keys (cmap (req_ctx r)) \<subseteq> list.set K" by simp
  with False r kf show ?thesis by (auto simp: s_step_def shrinks_def Let_def ctx_sub_def)
qed

lemma s_step_code [code]:
  "s_step C k r = (let m = cmap (req_ctx r);
       K = closeL (cbound (req_ctx r)) (\<lambda>x. map_option tfvl (Mapping.lookup m x)) (req_fvl r) [];
       b = rbound m K in
     if ctx_fast K m
     then (if b \<noteq> cbound (req_ctx r) then k (req_with (Ctx (ctx_canon m) b) r) else s_dispatch C k r)
     else k (req_with (Ctx (ctx_sub K m) b) r))"
  unfolding Let_def
  by (rule s_step_K) (simp_all add: restrict_def req_fvl closeL_keys closeL_dist Let_def)

end

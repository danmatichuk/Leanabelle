theory CIC
imports Main
begin

section \<open>Names\<close>

text \<open>
  Names of constants and of universe parameters: strings of 7-bit characters, as a type of its
  own. \<open>Name\<close> gives the name that is written as a string literal; \<open>name_str\<close> and \<open>name_lit\<close>
  give the characters of a name, as a list and as a literal.
\<close>

typedef name = "{cs :: string. \<forall>c \<in> set cs. \<not> digit7 c}"
  morphisms name_str Abs_name
  by (rule exI[of _ "[]"]) simp

definition Name :: "String.literal \<Rightarrow> name" where
  "Name l = Abs_name (String.explode l)"

definition name_lit :: "name \<Rightarrow> String.literal" where
  "name_lit n = String.implode (name_str n)"

lemma name_str_Name [simp]: "name_str (Name l) = String.explode l"
  unfolding Name_def using String.literal.explode[of l] by (simp add: Abs_name_inverse)

lemma name_lit_Name [simp]: "name_lit (Name l) = l"
  by (simp add: name_lit_def)

lemma Name_name_lit [simp]: "Name (name_lit n) = n"
proof -
  have "\<forall>c \<in> set (name_str n). \<not> digit7 c" using name_str[of n] by simp
  then have "map String.ascii_of (name_str n) = name_str n"
    by (intro map_idI) (simp add: String.ascii_of_idem)
  then show ?thesis
    by (simp add: name_lit_def name_str_inject[symmetric])
qed

lemma name_eq_iff: "n = m \<longleftrightarrow> name_lit n = name_lit m"
  by (metis Name_name_lit)

lemma Name_inject [simp]: "Name a = Name b \<longleftrightarrow> a = b"
  by (simp add: name_eq_iff)

type_alias fvarId = nat

context begin
qualified datatype level = Zero | Succ level | Max level level | IMax level level | Param name
qualified datatype literal = Nat nat | String string
end

type_alias level = CIC.level
type_alias literal = CIC.literal

section \<open>Universe levels\<close>

primrec evalL :: "(name \<Rightarrow> nat) \<Rightarrow> level \<Rightarrow> nat" where
  "evalL \<sigma> level.Zero = 0"
| "evalL \<sigma> (level.Succ l) = Suc (evalL \<sigma> l)"
| "evalL \<sigma> (level.Max l1 l2) = max (evalL \<sigma> l1) (evalL \<sigma> l2)"
| "evalL \<sigma> (level.IMax l1 l2) = (if evalL \<sigma> l2 = 0 then 0 else max (evalL \<sigma> l1) (evalL \<sigma> l2))"
| "evalL \<sigma> (level.Param p) = \<sigma> p"

definition leqL :: "level \<Rightarrow> level \<Rightarrow> bool" (infix \<open>\<le>\<^sub>L\<close> 50) where
  "l1 \<le>\<^sub>L l2 \<equiv> \<forall>\<sigma>. evalL \<sigma> l1 \<le> evalL \<sigma> l2"

definition equivL :: "level \<Rightarrow> level \<Rightarrow> bool" (infix \<open>\<approx>\<^sub>L\<close> 50) where
  "l1 \<approx>\<^sub>L l2 \<equiv> \<forall>\<sigma>. evalL \<sigma> l1 = evalL \<sigma> l2"

primrec substL :: "(name \<Rightarrow> level) \<Rightarrow> level \<Rightarrow> level" where
  "substL \<sigma> level.Zero = level.Zero"
| "substL \<sigma> (level.Succ l) = level.Succ (substL \<sigma> l)"
| "substL \<sigma> (level.Max l1 l2) = level.Max (substL \<sigma> l1) (substL \<sigma> l2)"
| "substL \<sigma> (level.IMax l1 l2) = level.IMax (substL \<sigma> l1) (substL \<sigma> l2)"
| "substL \<sigma> (level.Param p) = \<sigma> p"

primrec paramsL :: "level \<Rightarrow> name set" where
  "paramsL level.Zero = {}"
| "paramsL (level.Succ l) = paramsL l"
| "paramsL (level.Max l1 l2) = paramsL l1 \<union> paramsL l2"
| "paramsL (level.IMax l1 l2) = paramsL l1 \<union> paramsL l2"
| "paramsL (level.Param p) = {p}"

text \<open>Instantiating the universe parameters \<open>ps\<close> of a declaration with the levels \<open>us\<close>.\<close>
definition inst_params :: "name list \<Rightarrow> level list \<Rightarrow> name \<Rightarrow> level" where
  "inst_params ps us p \<equiv> case map_of (zip ps us) p of Some u \<Rightarrow> u | None \<Rightarrow> level.Param p"

lemma evalL_substL: "evalL \<rho> (substL \<sigma> l) = evalL (\<lambda>p. evalL \<rho> (\<sigma> p)) l"
  by (induction l) auto

lemma equivL_refl [simp]: "l \<approx>\<^sub>L l"
  and equivL_sym: "l1 \<approx>\<^sub>L l2 \<Longrightarrow> l2 \<approx>\<^sub>L l1"
  and equivL_trans: "l1 \<approx>\<^sub>L l2 \<Longrightarrow> l2 \<approx>\<^sub>L l3 \<Longrightarrow> l1 \<approx>\<^sub>L l3"
  by (auto simp: equivL_def)

lemma equivL_iff_leqL: "l1 \<approx>\<^sub>L l2 \<longleftrightarrow> l1 \<le>\<^sub>L l2 \<and> l2 \<le>\<^sub>L l1"
  by (auto simp: equivL_def leqL_def intro: antisym)

lemma equivL_substL: "l1 \<approx>\<^sub>L l2 \<Longrightarrow> substL \<sigma> l1 \<approx>\<^sub>L substL \<sigma> l2"
  by (simp add: equivL_def evalL_substL)

lemma imax_zero: "level.IMax u level.Zero \<approx>\<^sub>L level.Zero"
  and imax_succ: "level.IMax u (level.Succ v) \<approx>\<^sub>L level.Max u (level.Succ v)"
  by (auto simp: equivL_def)

section \<open>Expressions\<close>

text \<open>
  Locally nameless: \<open>BVar\<close> is a de Bruijn index, \<open>FVar\<close> a free variable. The body of
  \<open>Lam\<close>, \<open>ForallE\<close> and \<open>LetE\<close> (its last expression argument) is under one binder.
\<close>
datatype expr =
    BVar "nat"
  | FVar "fvarId"
  | Sort "level"
  | Const name "level list"
  | App expr expr
  | Lam expr expr
  | ForallE expr expr
  | LetE expr expr expr bool
  | Lit literal
  | Proj name nat expr

type_synonym envir = "(fvarId \<rightharpoonup> expr)"

abbreviation mkApps :: "expr \<Rightarrow> expr list \<Rightarrow> expr" where
  "mkApps \<equiv> foldl App"

context begin

subsection \<open>Traversals\<close>

fun
  foldE1 :: "(expr \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> expr \<Rightarrow> 'a \<Rightarrow> 'a" and
  foldE :: "(expr \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> expr \<Rightarrow> 'a \<Rightarrow> 'a" where
   "foldE f e a = f e (foldE1 f e a)"
 | "foldE1 f (App e1 e2) a = (foldE f e2 (foldE f e1 a))"
 | "foldE1 f (Lam e1 e2) a = (foldE f e2 (foldE f e1 a))"
 | "foldE1 f (ForallE e1 e2) a = (foldE f e2 (foldE f e1 a))"
 | "foldE1 f (LetE e1 e2 e3 _) a = foldE f e3 (foldE f e2 (foldE f e1 a))"
 | "foldE1 f (Proj _ _ e) a = foldE f e a"
 | "foldE1 _ _ a = a"

text \<open>
  \<open>mapE f k e\<close> replaces subterms top-down, like Lean's \<open>Expr.replace\<close>: \<open>f\<close> is given the number
  of binders above the subterm (counting from \<open>k\<close>); where it answers \<open>None\<close> the traversal
  descends.
\<close>
fun mapE1 :: "(nat \<Rightarrow> expr \<Rightarrow> expr option) \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" and
  mapE :: "(nat \<Rightarrow> expr \<Rightarrow> expr option) \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" where
  "mapE f k e = (case f k e of Some e' \<Rightarrow> e' | None \<Rightarrow> mapE1 f k e)"
| "mapE1 f k (App e1 e2) = App (mapE f k e1) (mapE f k e2)"
| "mapE1 f k (Lam e1 e2) = Lam (mapE f k e1) (mapE f (Suc k) e2)"
| "mapE1 f k (ForallE e1 e2) = ForallE (mapE f k e1) (mapE f (Suc k) e2)"
| "mapE1 f k (LetE e1 e2 e3 b) = LetE (mapE f k e1) (mapE f k e2) (mapE f (Suc k) e3) b"
| "mapE1 f k (Proj nm n e) = Proj nm n (mapE f k e)"
| "mapE1 _ _ e = e"

subsection \<open>Free variables, closedness\<close>

definition fvars :: "expr \<Rightarrow> fvarId set" where
  "fvars e \<equiv> foldE (\<lambda>e' S. case e' of FVar x \<Rightarrow> insert x S | _ \<Rightarrow> S) e {}"

text \<open>Universe parameters occurring in an expression.\<close>
definition paramsE :: "expr \<Rightarrow> name set" where
  "paramsE e \<equiv> foldE (\<lambda>e' S. case e' of Sort l \<Rightarrow> paramsL l \<union> S
                                     | Const _ ls \<Rightarrow> \<Union>(paramsL ` set ls) \<union> S | _ \<Rightarrow> S) e {}"

text \<open>\<open>lcAt k e\<close>: all loose bound variables of \<open>e\<close> are below \<open>k\<close>.\<close>
fun lcAt :: "nat \<Rightarrow> expr \<Rightarrow> bool" where
  "lcAt k (BVar i) = (i < k)"
| "lcAt k (App e1 e2) = (lcAt k e1 \<and> lcAt k e2)"
| "lcAt k (Lam e1 e2) = (lcAt k e1 \<and> lcAt (Suc k) e2)"
| "lcAt k (ForallE e1 e2) = (lcAt k e1 \<and> lcAt (Suc k) e2)"
| "lcAt k (LetE e1 e2 e3 _) = (lcAt k e1 \<and> lcAt k e2 \<and> lcAt (Suc k) e3)"
| "lcAt k (Proj _ _ e) = lcAt k e"
| "lcAt _ _ = True"

definition closed :: "expr \<Rightarrow> bool" where
  "closed e \<equiv> fvars e = {} \<and> lcAt 0 e"

private primrec fv' :: "expr \<Rightarrow> fvarId set" where
  "fv' (BVar _) = {}"
| "fv' (FVar x) = {x}"
| "fv' (Sort _) = {}"
| "fv' (Const _ _) = {}"
| "fv' (App e1 e2) = fv' e1 \<union> fv' e2"
| "fv' (Lam e1 e2) = fv' e1 \<union> fv' e2"
| "fv' (ForallE e1 e2) = fv' e1 \<union> fv' e2"
| "fv' (LetE e1 e2 e3 _) = fv' e1 \<union> fv' e2 \<union> fv' e3"
| "fv' (Lit _) = {}"
| "fv' (Proj _ _ e) = fv' e"

private lemma foldE_fv':
  "foldE (\<lambda>e' S. case e' of FVar x \<Rightarrow> insert x S | _ \<Rightarrow> S) e S = fv' e \<union> S"
  by (induction e arbitrary: S) auto

lemma fvars_simps [simp]:
  "fvars (BVar i) = {}"
  "fvars (FVar x) = {x}"
  "fvars (Sort l) = {}"
  "fvars (Const c us) = {}"
  "fvars (App e1 e2) = fvars e1 \<union> fvars e2"
  "fvars (Lam e1 e2) = fvars e1 \<union> fvars e2"
  "fvars (ForallE e1 e2) = fvars e1 \<union> fvars e2"
  "fvars (LetE e1 e2 e3 b) = fvars e1 \<union> fvars e2 \<union> fvars e3"
  "fvars (Lit lt) = {}"
  "fvars (Proj S i e) = fvars e"
  unfolding fvars_def foldE_fv' by auto

subsection \<open>Instantiation and abstraction\<close>

text \<open>
  \<open>instB as k e\<close> replaces the loose bound variables \<open>k, k+1, \<dots>\<close> of \<open>e\<close> by \<open>as ! 0, as ! 1, \<dots>\<close>
  and lowers the ones above. The \<open>as\<close> are meant to be locally closed, so they are not lifted.
\<close>
definition instB :: "expr list \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" where
  "instB as \<equiv> mapE (\<lambda>k e'. case e' of
       BVar i \<Rightarrow> if i < k then None
                 else if i - k < length as then Some (as ! (i - k))
                 else Some (BVar (i - length as))
     | _ \<Rightarrow> None)"

definition inst0 :: "expr \<Rightarrow> expr \<Rightarrow> expr" where
  "inst0 e1 e2 \<equiv> instB [e2] 0 e1"

text \<open>\<open>absF x k e\<close> turns the free variable \<open>x\<close> into the bound variable \<open>k\<close>.\<close>
definition absF :: "fvarId \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" where
  "absF x \<equiv> mapE (\<lambda>k e'. case e' of FVar y \<Rightarrow> if y = x then Some (BVar k) else None | _ \<Rightarrow> None)"

definition abs0 :: "fvarId \<Rightarrow> expr \<Rightarrow> expr" where
  "abs0 x \<equiv> absF x 0"

private lemma mapE1_depth_irrel: "mapE1 (\<lambda>_. g) k e = mapE1 (\<lambda>_. g) j e"
  by (induction e arbitrary: k j) (simp_all, metis+)

text \<open>Instantiating universe parameters.\<close>
definition instLE :: "name list \<Rightarrow> level list \<Rightarrow> expr \<Rightarrow> expr" where
  "instLE ps us \<equiv> mapE (\<lambda>_ e'. case e' of
       Sort l \<Rightarrow> Some (Sort (substL (inst_params ps us) l))
     | Const c ls \<Rightarrow> Some (Const c (map (substL (inst_params ps us)) ls))
     | _ \<Rightarrow> None) 0"

lemma instB_simps [simp]:
  "instB as k (BVar i) = (if i < k then BVar i else if i - k < length as then as ! (i - k)
                          else BVar (i - length as))"
  "instB as k (FVar x) = FVar x"
  "instB as k (Sort l) = Sort l"
  "instB as k (Const c us) = Const c us"
  "instB as k (App e1 e2) = App (instB as k e1) (instB as k e2)"
  "instB as k (Lam e1 e2) = Lam (instB as k e1) (instB as (Suc k) e2)"
  "instB as k (ForallE e1 e2) = ForallE (instB as k e1) (instB as (Suc k) e2)"
  "instB as k (LetE e1 e2 e3 b) = LetE (instB as k e1) (instB as k e2) (instB as (Suc k) e3) b"
  "instB as k (Lit lt) = Lit lt"
  "instB as k (Proj S i e) = Proj S i (instB as k e)"
  by (simp_all add: instB_def)

lemma absF_simps [simp]:
  "absF x k (BVar i) = BVar i"
  "absF x k (FVar y) = (if y = x then BVar k else FVar y)"
  "absF x k (Sort l) = Sort l"
  "absF x k (Const c us) = Const c us"
  "absF x k (App e1 e2) = App (absF x k e1) (absF x k e2)"
  "absF x k (Lam e1 e2) = Lam (absF x k e1) (absF x (Suc k) e2)"
  "absF x k (ForallE e1 e2) = ForallE (absF x k e1) (absF x (Suc k) e2)"
  "absF x k (LetE e1 e2 e3 b) = LetE (absF x k e1) (absF x k e2) (absF x (Suc k) e3) b"
  "absF x k (Lit lt) = Lit lt"
  "absF x k (Proj S i e) = Proj S i (absF x k e)"
  by (simp_all add: absF_def)

lemma instLE_simps [simp]:
  "instLE ps us (BVar i) = BVar i"
  "instLE ps us (FVar x) = FVar x"
  "instLE ps us (Sort l) = Sort (substL (inst_params ps us) l)"
  "instLE ps us (Const c ls) = Const c (map (substL (inst_params ps us)) ls)"
  "instLE ps us (App e1 e2) = App (instLE ps us e1) (instLE ps us e2)"
  "instLE ps us (Lam e1 e2) = Lam (instLE ps us e1) (instLE ps us e2)"
  "instLE ps us (ForallE e1 e2) = ForallE (instLE ps us e1) (instLE ps us e2)"
  "instLE ps us (LetE e1 e2 e3 b) = LetE (instLE ps us e1) (instLE ps us e2) (instLE ps us e3) b"
  "instLE ps us (Lit lt) = Lit lt"
  "instLE ps us (Proj S i e) = Proj S i (instLE ps us e)"
  by (simp_all add: instLE_def mapE1_depth_irrel[where k = "Suc 0" and j = 0]
               cong: option.case_cong)

lemma instB_lcAt: "lcAt k e \<Longrightarrow> instB as k e = e"
  by (induction k e rule: lcAt.induct) auto

lemma absF_fresh: "x \<notin> fvars e \<Longrightarrow> absF x k e = e"
  by (induction e arbitrary: k) auto

text \<open>Opening a binder with a fresh variable and closing it again is the identity.\<close>
lemma absF_instB: "x \<notin> fvars e \<Longrightarrow> lcAt (Suc k) e \<Longrightarrow> absF x k (instB [FVar x] k e) = e"
  by (induction e arbitrary: k) (auto simp: less_Suc_eq)

lemma abs0_inst0: "x \<notin> fvars e \<Longrightarrow> lcAt 1 e \<Longrightarrow> abs0 x (inst0 e (FVar x)) = e"
  by (simp add: abs0_def inst0_def absF_instB)

end

section \<open>Global environments\<close>

text \<open>
  A global environment holds what the Lean kernel keeps after checking declarations:

  \<^item> \<open>constants\<close>: the universe parameters and the type of each constant;
  \<^item> \<open>rules\<close>: computation rules \<open>(ps, n, lhs, rhs)\<close> with universe parameters \<open>ps\<close> and \<open>n\<close> pattern
    variables, which occur in \<open>lhs\<close> and \<open>rhs\<close> as the loose bound variables \<open>0, \<dots>, n - 1\<close>. They
    cover \<open>\<delta>\<close> (unfolding definitions), \<open>\<iota>\<close> (recursors on constructors) and the quotient rule;
  \<^item> \<open>structs\<close>: for each structure-like inductive type its constructor, number of parameters and
    number of fields, as used by projections and structure eta;
  \<^item> \<open>strict\<close>: for a recursor (or \<open>Quot.lift\<close>, \<open>Quot.ind\<close>), the position of its major premise,
    i.e. of the argument that weak head reduction evaluates first.

  Inductive types are represented only through the constants and rules they generate. The
  schema that checks an inductive declaration and derives its recursor is not formalised here.
\<close>
record env =
  constants :: "name \<rightharpoonup> name list \<times> expr"
  rules :: "(name list \<times> nat \<times> expr \<times> expr) set"
  structs :: "name \<rightharpoonup> name \<times> nat \<times> nat"
  strict :: "name \<rightharpoonup> nat"

definition inst_rule :: "name list \<Rightarrow> level list \<Rightarrow> expr list \<Rightarrow> expr \<Rightarrow> expr" where
  "inst_rule ps us as e \<equiv> instB as 0 (instLE ps us e)"

subsection \<open>Literals\<close>

text \<open>
  Literals abbreviate constructor terms. A natural number literal unfolds one \<open>Nat.succ\<close> at a
  time; a string literal unfolds to \<open>String.ofList\<close> applied to its list of characters (older
  versions of Lean use \<open>String.mk\<close> here). The constants involved are expected to be in the
  environment; nothing below depends on that.
\<close>
fun lit_unfold :: "literal \<Rightarrow> expr" where
  "lit_unfold (literal.Nat 0) = Const (Name STR ''Nat.zero'') []"
| "lit_unfold (literal.Nat (Suc n)) = App (Const (Name STR ''Nat.succ'') []) (Lit (literal.Nat n))"
| "lit_unfold (literal.String s) =
     App (Const (Name STR ''String.ofList'') [])
       (foldr (\<lambda>c l. App (App (App (Const (Name STR ''List.cons'') [level.Zero]) (Const (Name STR ''Char'') []))
                        (App (Const (Name STR ''Char.ofNat'') []) (Lit (literal.Nat (of_char c))))) l)
          s (App (Const (Name STR ''List.nil'') [level.Zero]) (Const (Name STR ''Char'') [])))"

subsection \<open>Projections\<close>

text \<open>Instantiating the leading binders of a type (the parameters of a constructor).\<close>
fun inst_foralls :: "expr list \<Rightarrow> expr \<Rightarrow> expr option" where
  "inst_foralls [] T = Some T"
| "inst_foralls (a # as) (ForallE A B) = inst_foralls as (inst0 B a)"
| "inst_foralls _ _ = None"

text \<open>
  \<open>proj_type S e j n T\<close>: \<open>T\<close> is the type of a constructor of \<open>S\<close> after its parameters and first
  \<open>j\<close> fields have been instantiated, the fields by the projections of \<open>e\<close>. The result is the type
  of field \<open>j + n\<close>.
\<close>
fun proj_type :: "name \<Rightarrow> expr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr option" where
  "proj_type S e j 0 (ForallE A B) = Some A"
| "proj_type S e j (Suc n) (ForallE A B) = proj_type S e (Suc j) n (inst0 B (Proj S j e))"
| "proj_type _ _ _ _ _ = None"

section \<open>Typing and definitional equality\<close>

text \<open>
  \<open>E;\<Gamma> \<turnstile> e : \<tau>\<close> and \<open>E;\<Gamma> \<turnstile> e \<equiv> e' : \<tau>\<close> are defined together, because conversion needs
  definitional equality, and proof irrelevance and eta need typing.

  Binders are opened with a variable \<open>x\<close> that is fresh for the context and for the body. A \<open>let\<close>
  is typed by substituting its value, so contexts carry no let-bound variables.

  The computation rules (\<open>beta\<close>, \<open>zeta\<close>, \<open>rule\<close>, \<open>proj_red\<close>, \<open>lit\<close>) are stated the way the
  kernel applies them: a redex that has type \<open>\<tau>\<close> equals its contractum at \<open>\<tau>\<close>.
\<close>
inductive typed :: "env \<Rightarrow> envir \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool"
    (\<open>(_;_ \<turnstile> _ : _)\<close> [51,51,51,51] 50)
  and defeq :: "env \<Rightarrow> envir \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool"
    (\<open>(_;_ \<turnstile> _ \<equiv> _ : _)\<close> [51,51,51,51,51] 50)
  for E :: env where
    lit_nat: "E;\<Gamma> \<turnstile> Lit (literal.Nat n) : Const (Name STR ''Nat'') []"
  | lit_str: "E;\<Gamma> \<turnstile> Lit (literal.String s) : Const (Name STR ''String'') []"
  | fvar: "\<Gamma> n = Some \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> FVar n : \<tau>"
  | sort: "E;\<Gamma> \<turnstile> Sort u : Sort (level.Succ u)"
  | const: "constants E c = Some (ps, \<tau>) \<Longrightarrow> length us = length ps \<Longrightarrow>
              E;\<Gamma> \<turnstile> Const c us : instLE ps us \<tau>"
  | app: "E;\<Gamma> \<turnstile> f : ForallE A B \<Longrightarrow> E;\<Gamma> \<turnstile> a : A \<Longrightarrow> E;\<Gamma> \<turnstile> App f a : inst0 B a"
  | forall: "E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<Longrightarrow>
              E;\<Gamma>(x \<mapsto> A) \<turnstile> inst0 B (FVar x) : Sort v \<Longrightarrow>
              E;\<Gamma> \<turnstile> ForallE A B : Sort (level.IMax u v)"
  | lam: "E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<Longrightarrow>
              E;\<Gamma>(x \<mapsto> A) \<turnstile> inst0 B (FVar x) : \<tau> \<Longrightarrow>
              E;\<Gamma> \<turnstile> Lam A B : ForallE A (abs0 x \<tau>)"
  | letE: "E;\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> v : A \<Longrightarrow> E;\<Gamma> \<turnstile> inst0 B v : \<tau> \<Longrightarrow>
              E;\<Gamma> \<turnstile> LetE A v B nd : \<tau>"
  | proj: "structs E S = Some (ctor, np, nf) \<Longrightarrow> constants E ctor = Some (ps, cty) \<Longrightarrow>
              length us = length ps \<Longrightarrow> length as = np \<Longrightarrow> i < nf \<Longrightarrow>
              E;\<Gamma> \<turnstile> e : mkApps (Const S us) as \<Longrightarrow>
              inst_foralls as (instLE ps us cty) = Some T \<Longrightarrow> proj_type S e 0 i T = Some \<tau> \<Longrightarrow>
              E;\<Gamma> \<turnstile> mkApps (Const S us) as : Sort l \<Longrightarrow>
              (l \<approx>\<^sub>L level.Zero \<longrightarrow> E;\<Gamma> \<turnstile> \<tau> : Sort level.Zero) \<Longrightarrow>
              E;\<Gamma> \<turnstile> Proj S i e : \<tau>"
  | conv: "E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> A \<equiv> B : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> e : B"

  | refl_eq: "E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e : A"
  | symm_eq: "E;\<Gamma> \<turnstile> e \<equiv> e' : A \<Longrightarrow> E;\<Gamma> \<turnstile> e' \<equiv> e : A"
  | trans_eq: "E;\<Gamma> \<turnstile> e1 \<equiv> e2 : A \<Longrightarrow> E;\<Gamma> \<turnstile> e2 \<equiv> e3 : A \<Longrightarrow> E;\<Gamma> \<turnstile> e1 \<equiv> e3 : A"
  | conv_eq: "E;\<Gamma> \<turnstile> e \<equiv> e' : A \<Longrightarrow> E;\<Gamma> \<turnstile> A \<equiv> B : Sort u \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : B"
  | sort_eq: "u \<approx>\<^sub>L v \<Longrightarrow> E;\<Gamma> \<turnstile> Sort u \<equiv> Sort v : Sort (level.Succ u)"
  | const_eq: "constants E c = Some (ps, \<tau>) \<Longrightarrow> length us = length ps \<Longrightarrow>
              list_all2 (\<approx>\<^sub>L) us vs \<Longrightarrow> E;\<Gamma> \<turnstile> Const c us \<equiv> Const c vs : instLE ps us \<tau>"
  | app_eq: "E;\<Gamma> \<turnstile> f \<equiv> f' : ForallE A B \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> a' : A \<Longrightarrow>
              E;\<Gamma> \<turnstile> App f a \<equiv> App f' a' : inst0 B a"
  | forall_eq: "E;\<Gamma> \<turnstile> A \<equiv> A' : Sort u \<Longrightarrow> \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<union> fvars B' \<Longrightarrow>
              E;\<Gamma>(x \<mapsto> A) \<turnstile> inst0 B (FVar x) \<equiv> inst0 B' (FVar x) : Sort v \<Longrightarrow>
              E;\<Gamma> \<turnstile> ForallE A B \<equiv> ForallE A' B' : Sort (level.IMax u v)"
  | lam_eq: "E;\<Gamma> \<turnstile> A \<equiv> A' : Sort u \<Longrightarrow> \<Gamma> x = None \<Longrightarrow> x \<notin> fvars B \<union> fvars B' \<Longrightarrow>
              E;\<Gamma>(x \<mapsto> A) \<turnstile> inst0 B (FVar x) \<equiv> inst0 B' (FVar x) : \<tau> \<Longrightarrow>
              E;\<Gamma> \<turnstile> Lam A B \<equiv> Lam A' B' : ForallE A (abs0 x \<tau>)"
  | proj_eq: "E;\<Gamma> \<turnstile> Proj S i e : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : T \<Longrightarrow>
              E;\<Gamma> \<turnstile> Proj S i e \<equiv> Proj S i e' : \<tau>"
  | beta: "E;\<Gamma> \<turnstile> App (Lam A b) a : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> App (Lam A b) a \<equiv> inst0 b a : \<tau>"
  | eta: "E;\<Gamma> \<turnstile> e : ForallE A B \<Longrightarrow> E;\<Gamma> \<turnstile> Lam A (App e (BVar 0)) \<equiv> e : ForallE A B"
  | zeta: "E;\<Gamma> \<turnstile> LetE A v b nd : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> LetE A v b nd \<equiv> inst0 b v : \<tau>"
  | proof_irrel: "E;\<Gamma> \<turnstile> p : Sort level.Zero \<Longrightarrow> E;\<Gamma> \<turnstile> h : p \<Longrightarrow> E;\<Gamma> \<turnstile> h' : p \<Longrightarrow>
              E;\<Gamma> \<turnstile> h \<equiv> h' : p"
  | rule: "(ps, n, lhs, rhs) \<in> rules E \<Longrightarrow> length us = length ps \<Longrightarrow> length as = n \<Longrightarrow>
              E;\<Gamma> \<turnstile> inst_rule ps us as lhs : \<tau> \<Longrightarrow>
              E;\<Gamma> \<turnstile> inst_rule ps us as lhs \<equiv> inst_rule ps us as rhs : \<tau>"
  | proj_red: "structs E S = Some (ctor, np, nf) \<Longrightarrow> length as = np + nf \<Longrightarrow> i < nf \<Longrightarrow>
              E;\<Gamma> \<turnstile> Proj S i (mkApps (Const ctor us) as) : \<tau> \<Longrightarrow>
              E;\<Gamma> \<turnstile> Proj S i (mkApps (Const ctor us) as) \<equiv> as ! (np + i) : \<tau>"
  | struct_eta: "structs E S = Some (ctor, np, nf) \<Longrightarrow> length as = np \<Longrightarrow>
              E;\<Gamma> \<turnstile> e : mkApps (Const S us) as \<Longrightarrow>
              E;\<Gamma> \<turnstile> mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i e) [0..<nf])
                    : mkApps (Const S us) as \<Longrightarrow>
              E;\<Gamma> \<turnstile> e \<equiv> mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i e) [0..<nf])
                    : mkApps (Const S us) as"
  | lit: "E;\<Gamma> \<turnstile> Lit l : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> Lit l \<equiv> lit_unfold l : \<tau>"

text \<open>The types in a context are types.\<close>
definition ctx_ok :: "env \<Rightarrow> envir \<Rightarrow> bool" where
  "ctx_ok E \<Gamma> \<equiv> \<forall>x \<tau>. \<Gamma> x = Some \<tau> \<longrightarrow> (\<exists>u. E;\<Gamma> \<turnstile> \<tau> : Sort u)"

text \<open>Definitional equality without the type, as the kernel's \<open>isDefEq\<close> sees it.\<close>
definition equivE :: "env \<Rightarrow> envir \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" (\<open>(_;_ \<turnstile> _ \<equiv> _)\<close> [51,51,51,51] 50) where
  "E;\<Gamma> \<turnstile> e \<equiv> e' \<equiv> \<exists>\<tau>. E;\<Gamma> \<turnstile> e \<equiv> e' : \<tau>"

section \<open>Weak head reduction\<close>

text \<open>
  One step of weak head reduction. Literals are values; they are unfolded only where a
  constructor is needed (the major premise of a recursor, the argument of a projection).
\<close>
inductive hstep :: "env \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" (\<open>(_ \<turnstile> _ \<leadsto> _)\<close> [51,51,51] 50)
  for E :: env where
    beta: "E \<turnstile> App (Lam A b) a \<leadsto> inst0 b a"
  | zeta: "E \<turnstile> LetE A v b nd \<leadsto> inst0 b v"
  | rule: "(ps, n, lhs, rhs) \<in> rules E \<Longrightarrow> length us = length ps \<Longrightarrow> length as = n \<Longrightarrow>
            E \<turnstile> inst_rule ps us as lhs \<leadsto> inst_rule ps us as rhs"
  | proj: "structs E S = Some (ctor, np, nf) \<Longrightarrow> length as = np + nf \<Longrightarrow> i < nf \<Longrightarrow>
            E \<turnstile> Proj S i (mkApps (Const ctor us) as) \<leadsto> as ! (np + i)"
  | app: "E \<turnstile> f \<leadsto> f' \<Longrightarrow> E \<turnstile> App f a \<leadsto> App f' a"
  | proj_arg: "E \<turnstile> e \<leadsto> e' \<Longrightarrow> E \<turnstile> Proj S i e \<leadsto> Proj S i e'"
  | proj_lit: "E \<turnstile> Proj S i (Lit l) \<leadsto> Proj S i (lit_unfold l)"
  | major: "strict E c = Some m \<Longrightarrow> m < length as \<Longrightarrow> E \<turnstile> as ! m \<leadsto> a' \<Longrightarrow>
            E \<turnstile> mkApps (Const c us) as \<leadsto> mkApps (Const c us) (as[m := a'])"
  | major_lit: "strict E c = Some m \<Longrightarrow> m < length as \<Longrightarrow> as ! m = Lit l \<Longrightarrow>
            E \<turnstile> mkApps (Const c us) as \<leadsto> mkApps (Const c us) (as[m := lit_unfold l])"

definition whnf_of :: "env \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "whnf_of E e e' \<equiv> (hstep E)\<^sup>*\<^sup>* e e' \<and> (\<nexists>e''. E \<turnstile> e' \<leadsto> e'')"

text \<open>
  Reduction need not terminate, even on well-typed terms, and the rules of an arbitrary
  environment may overlap, so \<open>whnf\<close> is the weak head normal form where there is exactly one.
\<close>
definition whnf :: "env \<Rightarrow> expr \<Rightarrow> expr" where
  "whnf E e \<equiv> if \<exists>!e'. whnf_of E e e' then THE e'. whnf_of E e e' else e"

section \<open>Well-formed environments\<close>

definition const_ok :: "env \<Rightarrow> name list \<Rightarrow> expr \<Rightarrow> bool" where
  "const_ok E ps \<tau> \<equiv> distinct ps \<and> closed \<tau> \<and> paramsE \<tau> \<subseteq> set ps \<and>
     (\<exists>u. E;Map.empty \<turnstile> \<tau> : Sort u)"

text \<open>A computation rule is acceptable if it is closed and preserves types.\<close>
definition rule_ok :: "env \<Rightarrow> name list \<times> nat \<times> expr \<times> expr \<Rightarrow> bool" where
  "rule_ok E \<equiv> \<lambda>(ps, n, lhs, rhs).
     distinct ps \<and> fvars lhs = {} \<and> fvars rhs = {} \<and> lcAt n lhs \<and> lcAt n rhs \<and>
     paramsE lhs \<union> paramsE rhs \<subseteq> set ps \<and>
     (\<forall>\<Gamma> us as \<tau>. length us = length ps \<longrightarrow> length as = n \<longrightarrow>
        E;\<Gamma> \<turnstile> inst_rule ps us as lhs : \<tau> \<longrightarrow> E;\<Gamma> \<turnstile> inst_rule ps us as rhs : \<tau>)"

definition env_le :: "env \<Rightarrow> env \<Rightarrow> bool" where
  "env_le E E' \<equiv> constants E \<subseteq>\<^sub>m constants E' \<and> rules E \<subseteq> rules E' \<and>
     structs E \<subseteq>\<^sub>m structs E' \<and> strict E \<subseteq>\<^sub>m strict E'"

text \<open>
  Environments are built one declaration at a time. \<open>axiom\<close> also covers opaque constants and
  theorems, whose bodies never unfold. \<open>block\<close> adds a group of constants and rules at once, as an
  inductive declaration or the quotient package does. It only asks that the new constants have
  types and the new rules preserve types; the conditions Lean puts on inductive declarations
  (such as strict positivity) are not captured, so \<open>block\<close> by itself does not guarantee
  consistency.
\<close>
inductive wf_env :: "env \<Rightarrow> bool" where
    empty: "wf_env \<lparr>constants = Map.empty, rules = {}, structs = Map.empty, strict = Map.empty\<rparr>"
  | axiom: "wf_env E \<Longrightarrow> constants E c = None \<Longrightarrow> const_ok E ps \<tau> \<Longrightarrow>
            wf_env (E\<lparr>constants := (constants E)(c \<mapsto> (ps, \<tau>))\<rparr>)"
  | defn: "wf_env E \<Longrightarrow> constants E c = None \<Longrightarrow> const_ok E ps \<tau> \<Longrightarrow>
            closed v \<Longrightarrow> paramsE v \<subseteq> set ps \<Longrightarrow> E;Map.empty \<turnstile> v : \<tau> \<Longrightarrow>
            wf_env (E\<lparr>constants := (constants E)(c \<mapsto> (ps, \<tau>)),
                      rules := insert (ps, 0, Const c (map level.Param ps), v) (rules E)\<rparr>)"
  | block: "wf_env E \<Longrightarrow> env_le E E' \<Longrightarrow>
            (\<forall>c ps \<tau>. constants E' c = Some (ps, \<tau>) \<longrightarrow> constants E c = None \<longrightarrow> const_ok E' ps \<tau>) \<Longrightarrow>
            (\<forall>\<rho> \<in> rules E' - rules E. rule_ok E' \<rho>) \<Longrightarrow>
            (\<forall>S ctor np nf. structs E' S = Some (ctor, np, nf) \<longrightarrow>
               S \<in> dom (constants E') \<and> ctor \<in> dom (constants E')) \<Longrightarrow>
            wf_env E'"

section \<open>Properties\<close>

subsection \<open>An example: the polymorphic identity function\<close>

lemma "E;Map.empty \<turnstile> Lam (Sort u) (Lam (BVar 0) (BVar 0))
                    : ForallE (Sort u) (ForallE (BVar 0) (BVar 1))"
proof -
  let ?\<Gamma>0 = "Map.empty(0 \<mapsto> Sort u)"
  let ?\<Gamma>1 = "?\<Gamma>0(1 \<mapsto> FVar 0)"
  have "E;?\<Gamma>1 \<turnstile> inst0 (BVar 0) (FVar 1) : FVar 0"
    by (simp add: inst0_def typed_defeq.fvar)
  moreover have "E;?\<Gamma>0 \<turnstile> FVar 0 : Sort u"
    by (simp add: typed_defeq.fvar)
  ultimately have "E;?\<Gamma>0 \<turnstile> Lam (FVar 0) (BVar 0) : ForallE (FVar 0) (abs0 1 (FVar 0))"
    by (intro typed_defeq.lam) auto
  then have "E;?\<Gamma>0 \<turnstile> inst0 (Lam (BVar 0) (BVar 0)) (FVar 0) : ForallE (FVar 0) (FVar 0)"
    by (simp add: inst0_def abs0_def)
  then have "E;Map.empty \<turnstile> Lam (Sort u) (Lam (BVar 0) (BVar 0))
                    : ForallE (Sort u) (abs0 0 (ForallE (FVar 0) (FVar 0)))"
    by (intro typed_defeq.lam[where u = "level.Succ u"] typed_defeq.sort) auto
  then show ?thesis
    by (simp add: abs0_def)
qed

subsection \<open>Inversion up to conversion\<close>

definition conv1 :: "env \<Rightarrow> envir \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "conv1 E \<Gamma> A B \<equiv> \<exists>u. E;\<Gamma> \<turnstile> A \<equiv> B : Sort u"

lemma typed_convs: "(conv1 E \<Gamma>)\<^sup>*\<^sup>* A B \<Longrightarrow> E;\<Gamma> \<turnstile> e : A \<Longrightarrow> E;\<Gamma> \<turnstile> e : B"
  by (induction rule: rtranclp_induct) (auto simp: conv1_def intro: typed_defeq.conv)

lemma defeq_convs: "(conv1 E \<Gamma>)\<^sup>*\<^sup>* A B \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : A \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : B"
  by (induction rule: rtranclp_induct) (auto simp: conv1_def intro: typed_defeq.conv_eq)

lemma app_inv_aux:
  "E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> \<forall>f a. e = App f a \<longrightarrow>
     (\<exists>A B. E;\<Gamma> \<turnstile> f : ForallE A B \<and> E;\<Gamma> \<turnstile> a : A \<and> (conv1 E \<Gamma>)\<^sup>*\<^sup>* (inst0 B a) \<tau>)"
  "E;\<Gamma> \<turnstile> e1 \<equiv> e2 : \<tau> \<Longrightarrow> True"
proof (induction rule: typed_defeq.inducts)
  case (app \<Gamma> f A B a)
  then show ?case by blast
next
  case (conv \<Gamma> e A B u)
  from conv have "conv1 E \<Gamma> A B"
    unfolding conv1_def by blast
  with conv show ?case
    by clarsimp (meson rtranclp.rtrancl_into_rtrancl)
qed auto

lemma app_inv:
  assumes "E;\<Gamma> \<turnstile> App f a : \<tau>"
  obtains A B where "E;\<Gamma> \<turnstile> f : ForallE A B" "E;\<Gamma> \<turnstile> a : A" "(conv1 E \<Gamma>)\<^sup>*\<^sup>* (inst0 B a) \<tau>"
  using app_inv_aux(1)[OF assms] by blast

lemma proj_inv_aux:
  "E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> \<forall>S i e0. e = Proj S i e0 \<longrightarrow> (\<exists>T. E;\<Gamma> \<turnstile> e0 : T)"
  "E;\<Gamma> \<turnstile> e1 \<equiv> e2 : \<tau> \<Longrightarrow> True"
  by (induction rule: typed_defeq.inducts) auto

lemma proj_inv:
  assumes "E;\<Gamma> \<turnstile> Proj S i e : \<tau>"
  obtains T where "E;\<Gamma> \<turnstile> e : T"
  using proj_inv_aux(1)[OF assms] by blast

subsection \<open>Reduction is sound for definitional equality\<close>

text \<open>Replacing one argument of an application spine by an equal one.\<close>
lemma mkApps_arg_eq:
  assumes eq: "\<And>T. E;\<Gamma> \<turnstile> a : T \<Longrightarrow> E;\<Gamma> \<turnstile> a \<equiv> a' : T"
  shows "m < length as \<Longrightarrow> as ! m = a \<Longrightarrow> E;\<Gamma> \<turnstile> mkApps h as : \<tau> \<Longrightarrow>
         E;\<Gamma> \<turnstile> mkApps h as \<equiv> mkApps h (as[m := a']) : \<tau>"
proof (induction as arbitrary: \<tau> rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc b bs)
  from snoc.prems(3) have ty: "E;\<Gamma> \<turnstile> App (mkApps h bs) b : \<tau>" by simp
  then obtain A B where f: "E;\<Gamma> \<turnstile> mkApps h bs : ForallE A B" and b: "E;\<Gamma> \<turnstile> b : A"
    and cv: "(conv1 E \<Gamma>)\<^sup>*\<^sup>* (inst0 B b) \<tau>"
    by (rule app_inv)
  show ?case
  proof (cases "m < length bs")
    case True
    with snoc.prems have "bs ! m = a" by (simp add: nth_append)
    from snoc.IH[OF True this f]
    have "E;\<Gamma> \<turnstile> mkApps h bs \<equiv> mkApps h (bs[m := a']) : ForallE A B" .
    from typed_defeq.app_eq[OF this typed_defeq.refl_eq[OF b]] cv True show ?thesis
      by (auto simp: list_update_append1 intro: defeq_convs)
  next
    case False
    with snoc.prems(1) have m: "m = length bs" by simp
    with snoc.prems(2) have "b = a" by simp
    with b eq have "E;\<Gamma> \<turnstile> b \<equiv> a' : A" by simp
    from typed_defeq.app_eq[OF typed_defeq.refl_eq[OF f] this] cv m show ?thesis
      by (auto intro: defeq_convs)
  qed
qed

text \<open>A head reduction step on a typed term is a definitional equality at its type.\<close>
theorem hstep_defeq:
  "E \<turnstile> e \<leadsto> e' \<Longrightarrow> E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
proof (induction arbitrary: \<tau> rule: hstep.induct)
  case (app f f' a)
  from app.prems obtain A B where f: "E;\<Gamma> \<turnstile> f : ForallE A B" and a: "E;\<Gamma> \<turnstile> a : A"
    and cv: "(conv1 E \<Gamma>)\<^sup>*\<^sup>* (inst0 B a) \<tau>"
    by (rule app_inv)
  from typed_defeq.app_eq[OF app.IH[OF f] typed_defeq.refl_eq[OF a]] cv show ?case
    by (rule defeq_convs[rotated])
next
  case (proj_arg e e' S i)
  from proj_arg.prems obtain T where "E;\<Gamma> \<turnstile> e : T" by (rule proj_inv)
  from typed_defeq.proj_eq[OF proj_arg.prems proj_arg.IH[OF this]] show ?case .
next
  case (proj_lit S i l)
  from proj_lit obtain T where "E;\<Gamma> \<turnstile> Lit l : T" by (rule proj_inv)
  from typed_defeq.proj_eq[OF proj_lit typed_defeq.lit[OF this]] show ?case .
next
  case (major c m as a' us)
  from major.IH have "\<And>T. E;\<Gamma> \<turnstile> as ! m : T \<Longrightarrow> E;\<Gamma> \<turnstile> as ! m \<equiv> a' : T" .
  from mkApps_arg_eq[OF this major.hyps(2) refl major.prems] show ?case .
next
  case (major_lit c m as l us)
  have "\<And>T. E;\<Gamma> \<turnstile> as ! m : T \<Longrightarrow> E;\<Gamma> \<turnstile> as ! m \<equiv> lit_unfold l : T"
    using major_lit.hyps(3) by (simp add: typed_defeq.lit)
  from mkApps_arg_eq[OF this major_lit.hyps(2) refl major_lit.prems] show ?case .
qed (auto intro: typed_defeq.beta typed_defeq.zeta typed_defeq.rule typed_defeq.proj_red)

end

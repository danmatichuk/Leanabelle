theory CIC_Wire
  imports CIC_Entries
begin

text \<open>
  Entries in a form that can be kept as compiled code.

  The entries of a batch of Lean declarations are compiled once into an ML structure
  (\<open>code_reflect\<close>); later evaluations refer to that structure in place of generating code for
  them again. Such a structure can only hold types that every generated program represents in
  the same way: types of the target language and plain datatypes that are reflected themselves.
  Names, numbers and closed terms are not of that kind (their code representations are
  abstract), so entries are written in a copy of their types over literals and target-language
  integers, and converted when they are used.
\<close>

section \<open>The types\<close>

datatype wlevel =
  WZero | WSucc wlevel | WMax wlevel wlevel | WIMax wlevel wlevel | WParam String.literal

datatype wlit = WNat integer | WStr "integer list"

datatype wexpr =
    WBVar integer
  | WFVar integer
  | WSort wlevel
  | WConst String.literal "wlevel list"
  | WApp wexpr wexpr
  | WLam wexpr wexpr
  | WForallE wexpr wexpr
  | WLetE wexpr wexpr wexpr bool
  | WLit wlit
  | WProj String.literal integer wexpr

datatype wentry =
    WDef String.literal "String.literal list" wexpr wexpr "integer option"
  | WStruct String.literal String.literal "String.literal list" wexpr wexpr integer integer
  | WThm String.literal "String.literal list" wexpr
  | WRule String.literal integer String.literal integer String.literal
  | WLitDef String.literal

section \<open>What they stand for\<close>

primrec level_of_w :: "wlevel \<Rightarrow> level" where
  "level_of_w WZero = level.Zero"
| "level_of_w (WSucc l) = level.Succ (level_of_w l)"
| "level_of_w (WMax a b) = level.Max (level_of_w a) (level_of_w b)"
| "level_of_w (WIMax a b) = level.IMax (level_of_w a) (level_of_w b)"
| "level_of_w (WParam p) = level.Param (Name p)"

primrec lit_of_w :: "wlit \<Rightarrow> literal" where
  "lit_of_w (WNat n) = literal.Nat (nat_of_integer n)"
| "lit_of_w (WStr s) = literal.String (map char_of_integer s)"

primrec expr_of_w :: "wexpr \<Rightarrow> expr" where
  "expr_of_w (WBVar i) = BVar (nat_of_integer i)"
| "expr_of_w (WFVar x) = FVar (nat_of_integer x)"
| "expr_of_w (WSort l) = Sort (level_of_w l)"
| "expr_of_w (WConst c us) = Const (Name c) (map level_of_w us)"
| "expr_of_w (WApp f a) = App (expr_of_w f) (expr_of_w a)"
| "expr_of_w (WLam A b) = Lam (expr_of_w A) (expr_of_w b)"
| "expr_of_w (WForallE A b) = ForallE (expr_of_w A) (expr_of_w b)"
| "expr_of_w (WLetE A v b nd) = LetE (expr_of_w A) (expr_of_w v) (expr_of_w b) nd"
| "expr_of_w (WLit l) = Lit (lit_of_w l)"
| "expr_of_w (WProj S i e) = Proj (Name S) (nat_of_integer i) (expr_of_w e)"

subsection \<open>Converting each subterm once\<close>

text \<open>
  A term of a module file shares its subterms, and so does its \<open>wexpr\<close>; \<open>expr_of_w\<close> by its
  equations would convert a shared subterm again wherever it occurs, and the checker would get
  every copy as a term of its own (a proof by \<open>omega\<close>: 9,000 subterms, 2.3 million unshared).
  In code the conversion goes through a table (\<open>smemo\<close>, \<open>CIC_SRun\<close>), so that a subterm is
  converted once and its result is shared. The hash looks at the top levels only.
\<close>
definition hash_wlit :: "String.literal \<Rightarrow> integer" where
  "hash_wlit l = fold (\<lambda>k h. (h * 31 + k) mod 1000003) (String.asciis_of_literal l) 7"

fun hash_w :: "nat \<Rightarrow> wexpr \<Rightarrow> integer" where
  "hash_w 0 w = 0"
| "hash_w (Suc d) (WBVar i) = 1 + i"
| "hash_w (Suc d) (WFVar x) = 2 + 7 * x"
| "hash_w (Suc d) (WSort l) = 3"
| "hash_w (Suc d) (WConst c us) = 5 + hash_wlit c"
| "hash_w (Suc d) (WApp f a) = (hash_w d f * 31 + hash_w d a * 17 + 11) mod 1000003"
| "hash_w (Suc d) (WLam A b) = (hash_w d A * 37 + hash_w d b * 19 + 13) mod 1000003"
| "hash_w (Suc d) (WForallE A b) = (hash_w d A * 41 + hash_w d b * 23 + 17) mod 1000003"
| "hash_w (Suc d) (WLetE A v b nd) =
     (hash_w d A * 43 + hash_w d v * 29 + hash_w d b * 3 + 19) mod 1000003"
| "hash_w (Suc d) (WLit l) = 27"
| "hash_w (Suc d) (WProj S i e) = (hash_w d e * 47 + i + 29) mod 1000003"

lemma hash_w_code [code]:
  "hash_w d w = (if d = 0 then 0 else (case w of
      WBVar i \<Rightarrow> 1 + i
    | WFVar x \<Rightarrow> 2 + 7 * x
    | WSort l \<Rightarrow> 3
    | WConst c us \<Rightarrow> 5 + hash_wlit c
    | WApp f a \<Rightarrow> (hash_w (d - 1) f * 31 + hash_w (d - 1) a * 17 + 11) mod 1000003
    | WLam A b \<Rightarrow> (hash_w (d - 1) A * 37 + hash_w (d - 1) b * 19 + 13) mod 1000003
    | WForallE A b \<Rightarrow> (hash_w (d - 1) A * 41 + hash_w (d - 1) b * 23 + 17) mod 1000003
    | WLetE A v b nd \<Rightarrow>
        (hash_w (d - 1) A * 43 + hash_w (d - 1) v * 29 + hash_w (d - 1) b * 3 + 19) mod 1000003
    | WLit l \<Rightarrow> 27
    | WProj S i e \<Rightarrow> (hash_w (d - 1) e * 47 + i + 29) mod 1000003))"
  by (cases d; cases w) simp_all

text \<open>
  In code the hash of a literal is computed on the characters with machine integers: the
  generated fold over \<open>String.asciis_of_literal\<close> builds a list and computes every step on
  arbitrary-precision integers, and these hashes (of the names of constants, here and in
  \<open>hash_name\<close>) were a third of the time of a module. The values stay below
  \<open>31 * 1000003 + 127\<close>; the characters of a literal are 7-bit, so \<open>Char.ord\<close> is what
  \<open>String.asciis_of_literal\<close> gives.
\<close>
code_printing
  constant hash_wlit \<rightharpoonup> (SML)
    "(fn s => IntInf.fromInt (CharVector.foldl (fn (c, h) => (h * 31 + Char.ord c) mod 1000003) 7 s))"

lemma hash_name_lit [code]: "hash_name c = hash_wlit (name_lit c)"
  by (simp add: hash_name_code hash_wlit_def)

definition hash_w_depth :: nat where "hash_w_depth = 6"

text \<open>\<open>expr_of_w\<close> with a table, which it ignores.\<close>
definition expr_of_w_m :: "(wexpr, expr) smemo_tab \<Rightarrow> wexpr \<Rightarrow> expr" where
  "expr_of_w_m T = expr_of_w"

lemma expr_of_w_m_code [code]:
  "expr_of_w_m T w = smemo T (hash_w hash_w_depth w) (\<lambda>w. case w of
      WBVar i \<Rightarrow> BVar (nat_of_integer i)
    | WFVar x \<Rightarrow> FVar (nat_of_integer x)
    | WSort l \<Rightarrow> Sort (level_of_w l)
    | WConst c us \<Rightarrow> Const (Name c) (map level_of_w us)
    | WApp f a \<Rightarrow> App (expr_of_w_m T f) (expr_of_w_m T a)
    | WLam A b \<Rightarrow> Lam (expr_of_w_m T A) (expr_of_w_m T b)
    | WForallE A b \<Rightarrow> ForallE (expr_of_w_m T A) (expr_of_w_m T b)
    | WLetE A v b nd \<Rightarrow> LetE (expr_of_w_m T A) (expr_of_w_m T v) (expr_of_w_m T b) nd
    | WLit l \<Rightarrow> Lit (lit_of_w l)
    | WProj S i e \<Rightarrow> Proj (Name S) (nat_of_integer i) (expr_of_w_m T e)) w"
  by (cases w) (simp_all add: smemo_def expr_of_w_m_def)

text \<open>Each conversion of a term from outside with a fresh table.\<close>
lemma expr_of_w_code [code]: "expr_of_w w = expr_of_w_m SMemo_Tab w"
  by (simp add: expr_of_w_m_def)

definition tm_of_w :: "wexpr \<Rightarrow> tm" where
  "tm_of_w w = the_tm (expr_of_w w)"

text \<open>
  In code a term from outside goes to the representation of terms (\<open>cexpr\<close>, \<open>CIC_Tm_Code\<close>)
  directly, through a table, each subterm once.
\<close>
definition cexpr_of_w_m :: "(wexpr, cexpr) smemo_tab \<Rightarrow> wexpr \<Rightarrow> cexpr" where
  "cexpr_of_w_m T w = cache (expr_of_w w)"

lemma cexpr_of_w_m_code [code]:
  "cexpr_of_w_m T w = smemo T (hash_w hash_w_depth w) (\<lambda>w. case w of
      WBVar i \<Rightarrow> XBVar (nat_of_integer i)
    | WFVar x \<Rightarrow> XFVar (nat_of_integer x)
    | WSort l \<Rightarrow> XSort (level_of_w l)
    | WConst c us \<Rightarrow> XConst (Name c) (map level_of_w us)
    | WApp f a \<Rightarrow> xApp (cexpr_of_w_m T f) (cexpr_of_w_m T a)
    | WLam A b \<Rightarrow> xLam (cexpr_of_w_m T A) (cexpr_of_w_m T b)
    | WForallE A b \<Rightarrow> xPi (cexpr_of_w_m T A) (cexpr_of_w_m T b)
    | WLetE A v b nd \<Rightarrow> xLet (cexpr_of_w_m T A) (cexpr_of_w_m T v) (cexpr_of_w_m T b) nd
    | WLit l \<Rightarrow> XLit (lit_of_w l)
    | WProj S i e \<Rightarrow> xProj (Name S) (nat_of_integer i) (cexpr_of_w_m T e)) w"
  by (cases w) (simp_all add: smemo_def cexpr_of_w_m_def)

lift_definition tm_of_w_c :: "wexpr \<Rightarrow> tm" is
  "\<lambda>w. let c = cexpr_of_w_m SMemo_Tab w in if clbr c = 0 then c else XSort level.Zero"
  by (auto simp: Let_def cexpr_of_w_m_def lcAt_lbr)

lemma tm_of_w_code [code]: "tm_of_w w = tm_of_w_c w"
proof (rule tm_eqI, simp only: tm_of_w_c.rep_eq)
  have "Rep_tm (the_tm e) = (if lcAt 0 e then e else Sort level.Zero)" for e
    using tm_of.rep_eq[of e] by (auto simp: the_tm_def tSort.rep_eq split: option.splits)
  then show "Rep_tm (tm_of_w w) =
      erase (let c = cexpr_of_w_m SMemo_Tab w in if clbr c = 0 then c else XSort level.Zero)"
    by (simp add: tm_of_w_def cexpr_of_w_m_def Let_def lcAt_lbr)
qed

primrec entry_of_w :: "wentry \<Rightarrow> entry" where
  "entry_of_w (WDef c ps ty v h) =
     EItem (Def (Name c, map Name ps, tm_of_w ty, tm_of_w v, map_option nat_of_integer h))"
| "entry_of_w (WStruct S ctor ps tyS cty np nf) =
     EItem (Struct (Name S, Name ctor, map Name ps, tm_of_w tyS, tm_of_w cty,
       nat_of_integer np, nat_of_integer nf))"
| "entry_of_w (WThm c ps ty) = EThm (Name c, map Name ps, tm_of_w ty)"
| "entry_of_w (WRule R n c np E) = ERule (Name R) (nat_of_integer n) (Name c) (nat_of_integer np) (Name E)"
| "entry_of_w (WLitDef D) = EItem (LitDef (Name D))"

section \<open>The types, compiled\<close>

code_reflect Lean_Wire
  datatypes wlevel = _ and wlit = _ and wexpr = _ and wentry = _

end

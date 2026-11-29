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

definition tm_of_w :: "wexpr \<Rightarrow> tm" where
  "tm_of_w w = the_tm (expr_of_w w)"

primrec entry_of_w :: "wentry \<Rightarrow> entry" where
  "entry_of_w (WDef c ps ty v h) =
     EItem (Def (Name c, map Name ps, tm_of_w ty, tm_of_w v, map_option nat_of_integer h))"
| "entry_of_w (WStruct S ctor ps tyS cty np nf) =
     EItem (Struct (Name S, Name ctor, map Name ps, tm_of_w tyS, tm_of_w cty,
       nat_of_integer np, nat_of_integer nf))"
| "entry_of_w (WThm c ps ty) = EThm (Name c, map Name ps, tm_of_w ty)"
| "entry_of_w (WRule R n c np E) = ERule (Name R) (nat_of_integer n) (Name c) (nat_of_integer np) (Name E)"

section \<open>The types, compiled\<close>

code_reflect Lean_Wire
  datatypes wlevel = _ and wlit = _ and wexpr = _ and wentry = _

end

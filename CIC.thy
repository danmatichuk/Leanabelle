theory CIC
imports Main
begin

type_alias name = string
type_alias fvarId = nat

context begin
qualified datatype level = Zero | Succ level | Max level level | IMax level level | Param name
qualified datatype literal = Nat nat | String string
end

type_alias level = CIC.level
type_alias literal = CIC.literal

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

context begin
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


fun mapE1 :: "(expr \<Rightarrow> expr) \<Rightarrow> expr \<Rightarrow> expr" and
  mapE :: "(expr \<Rightarrow> expr) \<Rightarrow> expr \<Rightarrow> expr" where
  "mapE f e = (if e = f e then mapE1 f e else f e)"
| "mapE1 f (App e1 e2) = App (mapE f e1) (mapE f e2)"
| "mapE1 f (Lam e1 e2) = Lam (mapE f e1) (mapE f e2)"
| "mapE1 f (ForallE e1 e2) = ForallE (mapE f e1) (mapE f e2)"
| "mapE1 f (LetE e1 e2 e3 b) = LetE (mapE f e1) (mapE f e2) (mapE f e3) b"
| "mapE1 f (Proj nm n e) = Proj nm n (mapE f e)"
| "mapE1 _ e = e"

definition inst0 :: "expr \<Rightarrow> expr \<Rightarrow> expr" where
  "inst0 e1 e2 \<equiv> mapE (\<lambda>e'. case e' of BVar 0 \<Rightarrow> e2 | BVar (Suc n) \<Rightarrow> BVar n | _ \<Rightarrow> e') e1"

definition abs0 :: "nat \<Rightarrow> expr \<Rightarrow> expr" where
  "abs0 n \<equiv> mapE (\<lambda>e'. case e' of FVar m \<Rightarrow> if m = n then BVar 0 else e' | BVar n \<Rightarrow> BVar (Suc n))"

definition whnf :: "envir \<Rightarrow> expr \<Rightarrow> expr" where
  "whnf \<Gamma> e \<equiv> undefined" (* TODO *)

inductive equivE :: "expr \<Rightarrow> envir \<Rightarrow> expr \<Rightarrow> bool" (\<open>(_ =\<^sub>_ _)\<close> [35,35] 35) where
  reflE: "e =\<^sub>\<Gamma> e"
  (* TODO *)

inductive typed :: "envir \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" (\<open>(_ \<turnstile> _ : _)\<close> [35,35] 35) where
    lit_nat: "\<Gamma> \<turnstile> Lit (literal.Nat n) : Const ''Nat'' []"
  | lit_str: "\<Gamma> \<turnstile> Lit (literal.String s) : Const ''String'' []"
  | fvar: "\<Gamma> n = Some \<tau> \<Longrightarrow> \<Gamma> \<turnstile> FVar n : \<tau>"
  | forall: "\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> \<Gamma> x = None \<Longrightarrow> 
              (\<Gamma>(x \<mapsto> A)) \<turnstile> inst0 B (FVar x) : Sort v \<Longrightarrow> \<Gamma> \<turnstile> ForallE A B : Sort (level.IMax u v)"
  | lam: "\<Gamma> \<turnstile> A : Sort u \<Longrightarrow> \<Gamma> x = None \<Longrightarrow> 
              (\<Gamma>(x \<mapsto> A)) \<turnstile> inst0 B (FVar x) : \<tau> \<Longrightarrow> \<Gamma> \<turnstile> Lam A B : ForallE A (abs0 x \<tau>)"  
  
end


end
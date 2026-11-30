theory CIC_Tm
  imports CIC_Sem
begin

text \<open>
  Closed terms and binder bodies as abstract types, so that "no dangling bound variable" is an
  invariant of the type and not a side condition of every lemma. For the code generator the
  abstraction is the identity.
\<close>

section \<open>The invariant is preserved by the operations\<close>

lemma lcAt_mono: "lcAt k e \<Longrightarrow> k \<le> k' \<Longrightarrow> lcAt k' e"
proof (induction e arbitrary: k k')
  case (Lam A b)
  from Lam.IH(1)[of k k'] Lam.IH(2)[of "Suc k" "Suc k'"] Lam.prems show ?case by simp
next
  case (ForallE A B)
  from ForallE.IH(1)[of k k'] ForallE.IH(2)[of "Suc k" "Suc k'"] ForallE.prems show ?case by simp
next
  case (LetE A v b nd)
  from LetE.IH(1)[of k k'] LetE.IH(2)[of k k'] LetE.IH(3)[of "Suc k" "Suc k'"] LetE.prems
  show ?case by simp
qed auto

lemma lcAt_instB: "lcAt (Suc k) e \<Longrightarrow> lcAt 0 a \<Longrightarrow> lcAt k (instB [a] k e)"
  by (induction e arbitrary: k) (auto intro: lcAt_mono)

lemma lcAt_inst0: "lcAt 1 b \<Longrightarrow> lcAt 0 a \<Longrightarrow> lcAt 0 (inst0 b a)"
  by (simp add: inst0_def lcAt_instB)

lemma lcAt_absF: "lcAt k e \<Longrightarrow> lcAt (Suc k) (absF x k e)"
  by (induction e arbitrary: k) (auto intro: lcAt_mono)

lemma lcAt_abs0: "lcAt 0 e \<Longrightarrow> lcAt 1 (abs0 x e)"
  by (simp add: abs0_def lcAt_absF)

lemma lcAt_instLE: "lcAt k (instLE ps us e) = lcAt k e"
  by (induction e arbitrary: k) auto

lemma lcAt_mkApps: "lcAt k (mkApps h as) \<longleftrightarrow> lcAt k h \<and> (\<forall>a \<in> list.set as. lcAt k a)"
  by (induction as arbitrary: h) auto

lemma lcAt_lit_unfold: "lcAt k (lit_unfold l)"
proof (cases l)
  case (Nat n)
  then show ?thesis by (cases n) auto
next
  case (String s)
  have "lcAt k (foldr (\<lambda>c l. App (App (App (Const (Name STR ''List.cons'') [level.Zero]) (Const (Name STR ''Char'') []))
          (App (Const (Name STR ''Char.ofNat'') []) (Lit (literal.Nat (of_char c))))) l)
        s (App (Const (Name STR ''List.nil'') [level.Zero]) (Const (Name STR ''Char'') [])))"
    by (induction s) auto
  with String show ?thesis by simp
qed

text \<open>A bound on the free variables, for choosing fresh ones.\<close>
primrec mfv :: "expr \<Rightarrow> nat" where
  "mfv (BVar _) = 0"
| "mfv (FVar x) = x"
| "mfv (Sort _) = 0"
| "mfv (Const _ _) = 0"
| "mfv (App e1 e2) = max (mfv e1) (mfv e2)"
| "mfv (Lam e1 e2) = max (mfv e1) (mfv e2)"
| "mfv (ForallE e1 e2) = max (mfv e1) (mfv e2)"
| "mfv (LetE e1 e2 e3 _) = max (mfv e1) (max (mfv e2) (mfv e3))"
| "mfv (Lit _) = 0"
| "mfv (Proj _ _ e) = mfv e"

lemma fvars_le_mfv: "x \<in> fvars e \<Longrightarrow> x \<le> mfv e"
  by (induction e) auto

section \<open>The types\<close>

typedef tm = "{e. lcAt 0 e}"
  by (rule exI[of _ "Sort level.Zero"]) simp

typedef body = "{e. lcAt 1 e}"
  by (rule exI[of _ "Sort level.Zero"]) simp

setup_lifting type_definition_tm
setup_lifting type_definition_body

instantiation tm :: equal
begin
lift_definition equal_tm :: "tm \<Rightarrow> tm \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

instantiation body :: equal
begin
lift_definition equal_body :: "body \<Rightarrow> body \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

subsection \<open>Constructors\<close>

lift_definition tFVar :: "fvarId \<Rightarrow> tm" is FVar by simp
lift_definition tSort :: "level \<Rightarrow> tm" is Sort by simp
lift_definition tConst :: "name \<Rightarrow> level list \<Rightarrow> tm" is Const by simp
lift_definition tApp :: "tm \<Rightarrow> tm \<Rightarrow> tm" is App by simp
lift_definition tLam :: "tm \<Rightarrow> body \<Rightarrow> tm" is Lam by simp
lift_definition tPi :: "tm \<Rightarrow> body \<Rightarrow> tm" is ForallE by simp
lift_definition tLet :: "tm \<Rightarrow> tm \<Rightarrow> body \<Rightarrow> bool \<Rightarrow> tm" is LetE by simp
lift_definition tLit :: "literal \<Rightarrow> tm" is Lit by simp
lift_definition tProj :: "name \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" is Proj by simp

lift_definition tApps :: "tm \<Rightarrow> tm list \<Rightarrow> tm" is mkApps
  by (auto simp: lcAt_mkApps list_all_iff list.pred_set)

lift_definition tLitUnfold :: "literal \<Rightarrow> tm" is lit_unfold
  by (rule lcAt_lit_unfold)

subsection \<open>Binders\<close>

text \<open>The body with its bound variable replaced by a term.\<close>
lift_definition bopen :: "body \<Rightarrow> tm \<Rightarrow> tm" is inst0
  by (rule lcAt_inst0)

text \<open>A term with a free variable turned into the bound variable of a body.\<close>
lift_definition bclose :: "fvarId \<Rightarrow> tm \<Rightarrow> body" is abs0
  by (rule lcAt_abs0)

subsection \<open>Other operations\<close>

lift_definition tInstL :: "name list \<Rightarrow> level list \<Rightarrow> tm \<Rightarrow> tm" is instLE
  by (simp add: lcAt_instLE)

text \<open>The number of leading binders of a type.\<close>
fun npis :: "expr \<Rightarrow> nat" where
  "npis (ForallE _ b) = Suc (npis b)"
| "npis _ = 0"

lift_definition tpis :: "tm \<Rightarrow> nat" is npis .

lift_definition tMaxFV :: "tm \<Rightarrow> nat" is mfv .
lift_definition bMaxFV :: "body \<Rightarrow> nat" is mfv .

text \<open>An expression as a term, if it is closed.\<close>
lift_definition (code_dt) tm_of :: "expr \<Rightarrow> tm option" is
  "\<lambda>e. if lcAt 0 e then Some e else None"
  by (auto simp: pred_option_def)

subsection \<open>Taking a term apart\<close>

text \<open>The head constructor of a term, with the subterms at their types.\<close>
datatype ('t, 'b) view =
    VFVar fvarId
  | VSort level
  | VConst name "level list"
  | VApp 't 't
  | VLam 't 'b
  | VPi 't 'b
  | VLet 't 't 'b bool
  | VLit literal
  | VProj name nat 't
  | VBad

lift_definition (code_dt) tview :: "tm \<Rightarrow> (tm, body) view" is
  "\<lambda>e. case e of
      BVar i \<Rightarrow> VBad
    | FVar x \<Rightarrow> VFVar x
    | Sort l \<Rightarrow> VSort l
    | Const c us \<Rightarrow> VConst c us
    | App f a \<Rightarrow> VApp f a
    | Lam A b \<Rightarrow> VLam A b
    | ForallE A b \<Rightarrow> VPi A b
    | LetE A v b nd \<Rightarrow> VLet A v b nd
    | Lit l \<Rightarrow> VLit l
    | Proj S i e \<Rightarrow> VProj S i e"
  by (auto split: expr.splits)

fun spine_aux :: "expr \<Rightarrow> expr list \<Rightarrow> expr \<times> expr list" where
  "spine_aux (App f a) as = spine_aux f (a # as)"
| "spine_aux h as = (h, as)"

lemma spine_aux_mkApps: "spine_aux e as = (h, bs) \<Longrightarrow> mkApps e as = mkApps h bs"
  by (induction e as rule: spine_aux.induct) auto

lemma spine_aux_lcAt: 
  "spine_aux e as = (h, bs) \<Longrightarrow> lcAt k e \<Longrightarrow> \<forall>a \<in> list.set as. lcAt k a \<Longrightarrow> 
   lcAt k h \<and> (\<forall>a \<in> list.set bs. lcAt k a)"
  by (induction e as rule: spine_aux.induct) auto

text \<open>Head and arguments of an application.\<close>
lift_definition (code_dt) tspine :: "tm \<Rightarrow> tm \<times> tm list" is "\<lambda>e. spine_aux e []"
  using spine_aux_lcAt[where as = "[]" and k = 0, OF prod.collapse[symmetric]]
  by (auto simp: pred_prod_beta list.pred_set)

lemma tview_eqs:
  "tview t = VFVar x \<Longrightarrow> t = tFVar x"
  "tview t = VSort l \<Longrightarrow> t = tSort l"
  "tview t = VConst c us \<Longrightarrow> t = tConst c us"
  "tview t = VApp f a \<Longrightarrow> t = tApp f a"
  "tview t = VLam A b \<Longrightarrow> t = tLam A b"
  "tview t = VPi A b \<Longrightarrow> t = tPi A b"
  "tview t = VLet A v b nd \<Longrightarrow> t = tLet A v b nd"
  "tview t = VLit lt \<Longrightarrow> t = tLit lt"
  "tview t = VProj S i e \<Longrightarrow> t = tProj S i e"
  by (transfer; auto split: expr.splits)+

lemma tview_not_bad [simp]: "tview t \<noteq> VBad"
  by transfer (auto split: expr.splits)

lemma tspine_eq: "tspine t = (h, as) \<Longrightarrow> t = tApps h as"
  by transfer (use spine_aux_mkApps in fastforce)

section \<open>Interpretation of terms and bodies\<close>

lift_definition sem :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> tm \<Rightarrow> V" is
  "\<lambda>M \<sigma> \<rho> e. interp M \<sigma> e \<rho> []" .

text \<open>A body is interpreted as a function of the value of its bound variable.\<close>
lift_definition semb :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> body \<Rightarrow> V \<Rightarrow> V" is
  "\<lambda>M \<sigma> \<rho> e v. interp M \<sigma> e \<rho> [v]" .

lemma sem_simps [simp]:
  "sem M \<sigma> \<rho> (tFVar x) = \<rho> x"
  "sem M \<sigma> \<rho> (tSort l) = sortV (evalL \<sigma> l)"
  "sem M \<sigma> \<rho> (tConst c us) = m_const M c (map (evalL \<sigma>) us)"
  "sem M \<sigma> \<rho> (tApp f a) = aapp (sem M \<sigma> \<rho> f) (sem M \<sigma> \<rho> a)"
  "sem M \<sigma> \<rho> (tLam A b) = alam (sem M \<sigma> \<rho> A) (semb M \<sigma> \<rho> b)"
  "sem M \<sigma> \<rho> (tPi A b) = aPi (sem M \<sigma> \<rho> A) (semb M \<sigma> \<rho> b)"
  "sem M \<sigma> \<rho> (tLet A v b nd) = semb M \<sigma> \<rho> b (sem M \<sigma> \<rho> v)"
  "sem M \<sigma> \<rho> (tLit lt) = m_lit M lt"
  "sem M \<sigma> \<rho> (tProj S i e) = m_proj M S i (sem M \<sigma> \<rho> e)"
  by (transfer, simp)+

lemma sem_bopen [simp]: "sem M \<sigma> \<rho> (bopen b a) = semb M \<sigma> \<rho> b (sem M \<sigma> \<rho> a)"
  by transfer (simp add: interp_inst0)

lemma semb_bclose [simp]: "semb M \<sigma> \<rho> (bclose x t) v = sem M \<sigma> (\<rho>(x := v)) t"
  by transfer (simp add: interp_abs0)

lemma sem_tApps: 
  "sem M \<sigma> \<rho> (tApps h as) = foldl aapp (sem M \<sigma> \<rho> h) (map (sem M \<sigma> \<rho>) as)"
  by (induction as arbitrary: h) (transfer, simp)+

lemma sem_fresh: "tMaxFV t < x \<Longrightarrow> sem M \<sigma> (\<rho>(x := v)) t = sem M \<sigma> \<rho> t"
  by transfer (metis fvars_le_mfv interp_fresh not_less)

lemma semb_fresh: "bMaxFV b < x \<Longrightarrow> semb M \<sigma> (\<rho>(x := v)) b = semb M \<sigma> \<rho> b"
  by transfer (metis fvars_le_mfv interp_fresh not_less)

lemma sem_tInstL:
  "sem M \<sigma> \<rho> (tInstL ps us t) = sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> t"
  by transfer (rule interp_instLE)

end

theory CIC_Subst
  imports CIC_Tm
begin

text \<open>
  Substitution for free variables, simultaneous: \<open>substM s e\<close> replaces every free variable
  \<open>x\<close> with \<open>s x = Some a\<close> by \<open>a\<close>, in one pass. The terms that come in are closed (locally:
  no loose bound variables), so nothing is lifted, and since the pass does not look into what it
  puts in, a variable of one of them is not replaced again.

  What it is for: a check made once with fresh variables for the parameters of a definition
  holds for the definition applied to any arguments of the parameters' types. Opening binders
  with the arguments is substituting them for the fresh variables, in what opening with the
  fresh variables gave; and substituting keeps the meaning of a term, with the variables valued
  as the arguments.
\<close>

section \<open>On expressions\<close>

primrec substM :: "(fvarId \<Rightarrow> expr option) \<Rightarrow> expr \<Rightarrow> expr" where
  "substM s (BVar i) = BVar i"
| "substM s (FVar x) = (case s x of Some a \<Rightarrow> a | None \<Rightarrow> FVar x)"
| "substM s (Sort l) = Sort l"
| "substM s (Const c us) = Const c us"
| "substM s (App e1 e2) = App (substM s e1) (substM s e2)"
| "substM s (Lam e1 e2) = Lam (substM s e1) (substM s e2)"
| "substM s (ForallE e1 e2) = ForallE (substM s e1) (substM s e2)"
| "substM s (LetE e1 e2 e3 b) = LetE (substM s e1) (substM s e2) (substM s e3) b"
| "substM s (Lit l) = Lit l"
| "substM s (Proj S i e) = Proj S i (substM s e)"

definition closedS :: "(fvarId \<Rightarrow> expr option) \<Rightarrow> bool" where
  "closedS s \<equiv> \<forall>x a. s x = Some a \<longrightarrow> lcAt 0 a"

lemma lcAt_substM: "closedS s \<Longrightarrow> lcAt k e \<Longrightarrow> lcAt k (substM s e)"
  by (induction e arbitrary: k) (auto simp: closedS_def intro: lcAt_mono split: option.splits)

lemma substM_fresh: "(\<forall>x \<in> fvars e. s x = None) \<Longrightarrow> substM s e = e"
  by (induction e) auto

lemma substM_instB:
  "closedS s \<Longrightarrow> substM s (instB bs k e) = instB (map (substM s) bs) k (substM s e)"
proof (induction e arbitrary: k)
  case (FVar x)
  show ?case
  proof (cases "s x")
    case (Some a)
    with FVar.prems have "lcAt 0 a" by (simp add: closedS_def)
    then have "lcAt k a" by (rule lcAt_mono) simp
    with Some show ?thesis by (simp add: instB_lcAt)
  qed simp
qed auto

lemma substM_inst0: "closedS s \<Longrightarrow> substM s (inst0 b a) = inst0 (substM s b) (substM s a)"
  by (simp add: inst0_def substM_instB)

lemma substM_mkApps: "substM s (mkApps h as) = mkApps (substM s h) (map (substM s) as)"
  by (induction as arbitrary: h) auto

lemma interp_substM:
  "closedS s \<Longrightarrow> interp M \<sigma> (substM s e) \<rho> stk =
     interp M \<sigma> e (\<lambda>x. case s x of Some a \<Rightarrow> interp M \<sigma> a \<rho> [] | None \<Rightarrow> \<rho> x) stk"
proof (induction e arbitrary: stk)
  case (FVar x)
  show ?case
  proof (cases "s x")
    case (Some a)
    with FVar.prems have "lcAt 0 a" by (simp add: closedS_def)
    then have "interp M \<sigma> a \<rho> stk = interp M \<sigma> a \<rho> []" by (rule interp_closed)
    with Some show ?thesis by simp
  qed simp
qed auto

lemma spine_aux_substM:
  "spine_aux e acc = (h, bs) \<Longrightarrow> (\<forall>x. h \<noteq> FVar x) \<Longrightarrow>
   spine_aux (substM s e) (map (substM s) acc) = (substM s h, map (substM s) bs)"
proof (induction e acc rule: spine_aux.induct)
  case (1 f a as)
  then show ?case by simp
qed (auto split: option.splits)

lemma substM_fresh_mfv: "(\<forall>x. s x \<noteq> None \<longrightarrow> mfv e < x) \<Longrightarrow> substM s e = e"
  by (rule substM_fresh) (use fvars_le_mfv in fastforce)

section \<open>On terms and bodies\<close>

lift_definition tsubst :: "(fvarId \<Rightarrow> tm option) \<Rightarrow> tm \<Rightarrow> tm" is substM
  by (auto intro!: lcAt_substM simp: closedS_def pred_fun_def option.pred_set)

lift_definition bsubst :: "(fvarId \<Rightarrow> tm option) \<Rightarrow> body \<Rightarrow> body" is substM
  by (auto intro!: lcAt_substM simp: closedS_def pred_fun_def option.pred_set)

lemma closedS_Rep: "closedS (\<lambda>x. map_option Rep_tm (s x))"
  using Rep_tm by (auto simp: closedS_def)

lemma sem_tsubst:
  "sem M \<sigma> \<rho> (tsubst s t) =
     sem M \<sigma> (\<lambda>x. case s x of Some a \<Rightarrow> sem M \<sigma> \<rho> a | None \<Rightarrow> \<rho> x) t"
proof transfer
  fix M \<sigma> \<rho> and s :: "fvarId \<Rightarrow> expr option" and t
  assume s: "pred_fun \<top> (pred_option (lcAt 0)) s" and "lcAt 0 t"
  from s have c: "closedS s" by (auto simp: closedS_def pred_fun_def option.pred_set)
  show "interp M \<sigma> (substM s t) \<rho> [] =
    interp M \<sigma> t (\<lambda>x. case s x of Some a \<Rightarrow> interp M \<sigma> a \<rho> [] | None \<Rightarrow> \<rho> x) []"
    by (rule interp_substM[OF c])
qed

lemma tsubst_bopen: "tsubst s (bopen b a) = bopen (bsubst s b) (tsubst s a)"
  by transfer (simp add: substM_inst0 closedS_def pred_fun_def option.pred_set)

lemma tsubst_fresh: "(\<forall>x. s x \<noteq> None \<longrightarrow> tMaxFV t < x) \<Longrightarrow> tsubst s t = t"
  by transfer (simp add: substM_fresh_mfv)

lemma bsubst_fresh: "(\<forall>x. s x \<noteq> None \<longrightarrow> bMaxFV b < x) \<Longrightarrow> bsubst s b = b"
  by transfer (simp add: substM_fresh_mfv)

lemma tsubst_tFVar: "tsubst s (tFVar x) = (case s x of Some a \<Rightarrow> a | None \<Rightarrow> tFVar x)"
  by transfer (auto split: option.splits)

lemma tview_tsubst:
  "tview t = VLam A b \<Longrightarrow> tview (tsubst s t) = VLam (tsubst s A) (bsubst s b)"
  "tview t = VPi A b \<Longrightarrow> tview (tsubst s t) = VPi (tsubst s A) (bsubst s b)"
  "tview t = VConst c us \<Longrightarrow> tview (tsubst s t) = VConst c us"
  "tview t = VLet A v b nd \<Longrightarrow> tview (tsubst s t) = VLet (tsubst s A) (tsubst s v) (bsubst s b) nd"
  by (transfer; auto split: expr.splits)+

lemma tspine_tsubst:
  "tspine t = (h, as) \<Longrightarrow> tview h = VConst c us \<Longrightarrow>
   tspine (tsubst s t) = (h, map (tsubst s) as)"
  by transfer (auto split: expr.splits dest: spine_aux_substM[where acc = "[]"])

end

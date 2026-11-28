theory CIC_Model_Defs
  imports CIC_Model
begin

text \<open>What the interpretation of an expression depends on.\<close>

section \<open>What the interpretation of an expression depends on\<close>

primrec lparams :: "level \<Rightarrow> name list" where
  "lparams level.Zero = []"
| "lparams (level.Succ l) = lparams l"
| "lparams (level.Max a b) = lparams a @ lparams b"
| "lparams (level.IMax a b) = lparams a @ lparams b"
| "lparams (level.Param p) = [p]"

lemma evalL_cong: "(\<And>p. p \<in> list.set (lparams l) \<Longrightarrow> \<sigma> p = \<sigma>' p) \<Longrightarrow> evalL \<sigma> l = evalL \<sigma>' l"
  by (induction l) auto

text \<open>The constants and the universe parameters that occur in an expression.\<close>
primrec econsts :: "expr \<Rightarrow> name list" where
  "econsts (BVar _) = []"
| "econsts (FVar _) = []"
| "econsts (Sort _) = []"
| "econsts (Const c _) = [c]"
| "econsts (App e1 e2) = econsts e1 @ econsts e2"
| "econsts (Lam e1 e2) = econsts e1 @ econsts e2"
| "econsts (ForallE e1 e2) = econsts e1 @ econsts e2"
| "econsts (LetE e1 e2 e3 _) = econsts e1 @ econsts e2 @ econsts e3"
| "econsts (Lit _) = []"
| "econsts (Proj _ _ e) = econsts e"

primrec eparams :: "expr \<Rightarrow> name list" where
  "eparams (BVar _) = []"
| "eparams (FVar _) = []"
| "eparams (Sort l) = lparams l"
| "eparams (Const _ us) = concat (map lparams us)"
| "eparams (App e1 e2) = eparams e1 @ eparams e2"
| "eparams (Lam e1 e2) = eparams e1 @ eparams e2"
| "eparams (ForallE e1 e2) = eparams e1 @ eparams e2"
| "eparams (LetE e1 e2 e3 _) = eparams e1 @ eparams e2 @ eparams e3"
| "eparams (Lit _) = []"
| "eparams (Proj _ _ e) = eparams e"

primrec nofv :: "expr \<Rightarrow> bool" where
  "nofv (BVar _) = True"
| "nofv (FVar _) = False"
| "nofv (Sort _) = True"
| "nofv (Const _ _) = True"
| "nofv (App e1 e2) = (nofv e1 \<and> nofv e2)"
| "nofv (Lam e1 e2) = (nofv e1 \<and> nofv e2)"
| "nofv (ForallE e1 e2) = (nofv e1 \<and> nofv e2)"
| "nofv (LetE e1 e2 e3 _) = (nofv e1 \<and> nofv e2 \<and> nofv e3)"
| "nofv (Lit _) = True"
| "nofv (Proj _ _ e) = nofv e"

lemma nofv_fvars: "nofv e \<Longrightarrow> fvars e = {}"
  by (induction e) auto

lemma interp_cong:
  assumes "m_proj M = m_proj M'" "m_lit M = m_lit M'"
  shows "(\<And>c. c \<in> list.set (econsts e) \<Longrightarrow> m_const M c = m_const M' c) \<Longrightarrow>
    (\<And>p. p \<in> list.set (eparams e) \<Longrightarrow> \<sigma> p = \<sigma>' p) \<Longrightarrow>
    interp M \<sigma> e \<rho> stk = interp M' \<sigma>' e \<rho> stk"
proof (induction e arbitrary: stk)
  case (Sort l)
  then show ?case by (simp add: evalL_cong[of l \<sigma> \<sigma>'])
next
  case (Const c us)
  have eq: "map (evalL \<sigma>) us = map (evalL \<sigma>') us"
    using Const.prems(2) by (intro map_cong refl evalL_cong) auto
  show ?case using Const.prems(1) by (simp add: eq)
next
  case (App e1 e2)
  from App.IH(1)[of stk] App.IH(2)[of stk] App.prems show ?case by simp
next
  case (Lam e1 e2)
  from Lam.IH(1)[of stk] Lam.IH(2)[of "v # stk" for v] Lam.prems show ?case by simp
next
  case (ForallE e1 e2)
  from ForallE.IH(1)[of stk] ForallE.IH(2)[of "v # stk" for v] ForallE.prems show ?case by simp
next
  case (LetE e1 e2 e3 nd)
  from LetE.IH(2)[of stk] LetE.IH(3)[of "v # stk" for v] LetE.prems show ?case by simp
next
  case (Proj S i e)
  from Proj.IH[of stk] Proj.prems assms show ?case by simp
qed (use assms in simp_all)

lift_definition tconsts :: "tm \<Rightarrow> name list" is econsts .
lift_definition tparams :: "tm \<Rightarrow> name list" is eparams .
lift_definition tnofv :: "tm \<Rightarrow> bool" is nofv .

text \<open>
  A term means the same in two models that agree on its constants, under two level assignments
  that agree on its parameters; and without free variables, under any two valuations.
\<close>
lemma sem_cong1:
  assumes "m_proj M = m_proj M'" "m_lit M = m_lit M'"
    and "\<And>c. c \<in> list.set (tconsts t) \<Longrightarrow> m_const M c = m_const M' c"
    and "\<And>p. p \<in> list.set (tparams t) \<Longrightarrow> \<sigma> p = \<sigma>' p"
  shows "sem M \<sigma> \<rho> t = sem M' \<sigma>' \<rho> t"
  using assms(3,4) unfolding sem.rep_eq tconsts.rep_eq tparams.rep_eq
  by (rule interp_cong[OF assms(1,2)])

lemma sem_nofv: "tnofv t \<Longrightarrow> sem M \<sigma> \<rho> t = sem M \<sigma> \<rho>' t"
  unfolding sem.rep_eq tnofv.rep_eq
  by (rule interp_fvars) (simp add: nofv_fvars)

lemma sem_cong:
  assumes "m_proj M = m_proj M'" "m_lit M = m_lit M'"
    and "\<And>c. c \<in> list.set (tconsts t) \<Longrightarrow> m_const M c = m_const M' c"
    and "\<And>p. p \<in> list.set (tparams t) \<Longrightarrow> \<sigma> p = \<sigma>' p"
    and "tnofv t"
  shows "sem M \<sigma> \<rho> t = sem M' \<sigma>' \<rho>' t"
  using sem_cong1[OF assms(1-4), where \<rho> = \<rho>] sem_nofv[OF assms(5), where M = M' and \<sigma> = \<sigma>' and \<rho> = \<rho> and \<rho>' = \<rho>']
  by simp

end

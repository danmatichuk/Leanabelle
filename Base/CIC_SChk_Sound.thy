theory CIC_SChk_Sound
  imports CIC_SChk
begin

text \<open>
  Soundness of the checker of \<open>CIC_SChk.thy\<close> against the interpretation: an inferred type
  contains the term's value, and terms found equal have equal values. No typing judgment and no
  metatheory is involved.
\<close>

section \<open>Contexts\<close>

text \<open>
  The values of the variables lie in their types, and the bound of the context is above every
  variable and every free variable of their types.
\<close>
definition ctxs :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> tctx \<Rightarrow> bool" where
  "ctxs M \<sigma> \<rho> \<Gamma> = (\<forall>x A. Mapping.lookup (cmap \<Gamma>) x = Some A \<longrightarrow>
     \<rho> x \<in> elts (sem M \<sigma> \<rho> A) \<and> x < cbound \<Gamma> \<and> tMaxFV A < cbound \<Gamma>)"

lemma ctxs_cnil [simp]: "ctxs M \<sigma> \<rho> cnil"
  by (simp add: ctxs_def cnil_def)

lemma ctxs_lookup: "ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> ctx_ty \<Gamma> x = Some A \<Longrightarrow> \<rho> x \<in> elts (sem M \<sigma> \<rho> A)"
  by (simp add: ctxs_def ctx_ty_def)

lemma tfresh_gt: "n < tfresh \<Gamma> n"
  by (simp add: tfresh_def)

lemma tfresh_bound: "cbound \<Gamma> \<le> tfresh \<Gamma> n"
  by (simp add: tfresh_def)

text \<open>A variable above the bound of the context can be given any value.\<close>
lemma ctxs_upd:
  assumes c: "ctxs M \<sigma> \<rho> \<Gamma>" and b: "cbound \<Gamma> \<le> x"
  shows "ctxs M \<sigma> (\<rho>(x := v)) \<Gamma>"
  unfolding ctxs_def
proof (intro allI impI)
  fix y B assume "Mapping.lookup (cmap \<Gamma>) y = Some B"
  with c have h: "\<rho> y \<in> elts (sem M \<sigma> \<rho> B)" "y < cbound \<Gamma>" "tMaxFV B < cbound \<Gamma>"
    by (auto simp: ctxs_def)
  with b have "y \<noteq> x" "tMaxFV B < x" by auto
  with h show "(\<rho>(x := v)) y \<in> elts (sem M \<sigma> (\<rho>(x := v)) B) \<and> y < cbound \<Gamma> \<and> tMaxFV B < cbound \<Gamma>"
    by (simp add: sem_fresh)
qed

lemma ctxs_extend:
  assumes c: "ctxs M \<sigma> \<rho> \<Gamma>" and x: "x = tfresh \<Gamma> n" and A: "tMaxFV A \<le> n"
    and v: "v \<in> elts (sem M \<sigma> \<rho> A)"
  shows "ctxs M \<sigma> (\<rho>(x := v)) (cext x A \<Gamma>)"
proof -
  have xn: "tMaxFV A < x" using A tfresh_gt[of n \<Gamma>] x by simp
  have xb: "cbound \<Gamma> \<le> x" using x tfresh_bound by simp
  from ctxs_upd[OF c xb] have c': "ctxs M \<sigma> (\<rho>(x := v)) \<Gamma>" .
  have sA: "sem M \<sigma> (\<rho>(x := v)) A = sem M \<sigma> \<rho> A" using xn by (simp add: sem_fresh)
  show ?thesis
  proof (unfold ctxs_def cext_def tctx.sel, intro allI impI)
    fix y B assume l: "Mapping.lookup (Mapping.update x A (cmap \<Gamma>)) y = Some B"
    show "(\<rho>(x := v)) y \<in> elts (sem M \<sigma> (\<rho>(x := v)) B) \<and>
      y < max (cbound \<Gamma>) (Suc (max x (tMaxFV A))) \<and> tMaxFV B < max (cbound \<Gamma>) (Suc (max x (tMaxFV A)))"
    proof (cases "y = x")
      case True
      with l have "B = A" by (simp add: lookup_update')
      with True v sA show ?thesis by auto
    next
      case False
      with l have "Mapping.lookup (cmap \<Gamma>) y = Some B" by (simp add: lookup_update')
      with c' have "(\<rho>(x := v)) y \<in> elts (sem M \<sigma> (\<rho>(x := v)) B)" "y < cbound \<Gamma>" "tMaxFV B < cbound \<Gamma>"
        unfolding ctxs_def by blast+
      then show ?thesis by (simp add: less_max_iff_disj)
    qed
  qed
qed

text \<open>The part of a context that is kept holds, with the bound computed from it.\<close>
lemma rbound_fold_ge:
  "b \<le> fold (\<lambda>x b. case Mapping.lookup m x of Some A \<Rightarrow> max b (Suc (max x (tMaxFV A))) | None \<Rightarrow> b) K b"
proof (induction K arbitrary: b)
  case (Cons y K)
  show ?case
    by (cases "Mapping.lookup m y") (auto intro: order_trans[OF _ Cons.IH])
qed simp

lemma rbound_fold_mem:
  "y \<in> list.set K \<Longrightarrow> Mapping.lookup m y = Some B \<Longrightarrow>
   Suc (max y (tMaxFV B)) \<le> fold (\<lambda>x b. case Mapping.lookup m x of Some A \<Rightarrow> max b (Suc (max x (tMaxFV A))) | None \<Rightarrow> b) K b"
proof (induction K arbitrary: b)
  case (Cons z K)
  show ?case
  proof (cases "z = y")
    case True
    with Cons.prems show ?thesis
      using rbound_fold_ge[of "max b (Suc (max y (tMaxFV B)))" m K] by simp
  next
    case False
    with Cons.prems have "y \<in> list.set K" by simp
    from Cons.IH[OF this Cons.prems(2)] show ?thesis by (cases "Mapping.lookup m z") simp_all
  qed
qed simp

lemma ctxs_restrict:
  assumes c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "ctxs M \<sigma> \<rho> (restrict \<Gamma> S)"
proof -
  have "ctxs M \<sigma> \<rho> (Ctx (Mapping.filter (\<lambda>x _. x \<in> list.set K) (cmap \<Gamma>)) (rbound (cmap \<Gamma>) K))" for K
    unfolding ctxs_def tctx.sel
  proof (intro allI impI)
    fix y B assume "Mapping.lookup (Mapping.filter (\<lambda>x _. x \<in> list.set K) (cmap \<Gamma>)) y = Some B"
    then have l: "Mapping.lookup (cmap \<Gamma>) y = Some B" and k: "y \<in> list.set K"
      by (auto simp: lookup_filter split: option.splits if_splits)
    from c l have "\<rho> y \<in> elts (sem M \<sigma> \<rho> B)" by (auto simp: ctxs_def)
    moreover have "Suc (max y (tMaxFV B)) \<le> rbound (cmap \<Gamma>) K"
      using rbound_fold_mem[OF k l, of 0] by (simp add: rbound_def)
    ultimately show "\<rho> y \<in> elts (sem M \<sigma> \<rho> B) \<and> y < rbound (cmap \<Gamma>) K \<and> tMaxFV B < rbound (cmap \<Gamma>) K"
      by (simp add: Suc_le_eq)
  qed
  then show ?thesis by (simp add: restrict_def Let_def)
qed

section \<open>Typed argument lists\<close>

text \<open>The values of the arguments lie in the argument types of \<open>T\<close>, one after the other.\<close>
fun sem_spine :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> tm \<Rightarrow> tm list \<Rightarrow> bool" where
  "sem_spine M \<sigma> \<rho> T [] = True"
| "sem_spine M \<sigma> \<rho> T (a # as) = (case tview T of
      VPi A B \<Rightarrow> sem M \<sigma> \<rho> a \<in> elts (sem M \<sigma> \<rho> A) \<and> sem_spine M \<sigma> \<rho> (bopen B a) as
    | _ \<Rightarrow> False)"

section \<open>What a model has to satisfy\<close>

text \<open>
  The interpretation of the constants agrees with an environment: constants lie in their
  types, definitions equal their values, natural number literals are what they unfold to, and
  the rules of recursors and projections hold for well-typed arguments.
\<close>
locale smodel =
  fixes M :: model and C :: senv
  assumes const_ok:
    "s_const C c = Some (ps, \<tau>) \<Longrightarrow> length us = length ps \<Longrightarrow>
     m_const M c (map (evalL \<sigma>) us) \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> \<tau>)"
  and defn_ok:
    "s_defn C c = Some (ps, v, h) \<Longrightarrow> length us = length ps \<Longrightarrow>
     m_const M c (map (evalL \<sigma>) us) = sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> v"
  and nat_lit_ok: "m_lit M (literal.Nat n) \<in> elts (m_const M (Name STR ''Nat'') [])"
  and lit_unfold_ok: "sem M \<sigma> \<rho> (tLitUnfold (literal.Nat n)) = m_lit M (literal.Nat n)"
  and natop_ok:
    "s_natop C c = Some (FOp opn) \<Longrightarrow>
     aapp (aapp (m_const M c []) (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
     m_lit M (literal.Nat (nat_op opn m n))"
  and eq_ok:
    "w \<in> elts (aapp (aapp (aapp (m_const M (Name STR ''Eq'') [u]) A) a) b) \<Longrightarrow> a = b"
  and nat_rec_zero_ok:
    "s_const C (Name STR ''Nat.rec'') = Some (ps, cty) \<Longrightarrow> length us = length ps \<Longrightarrow>
     sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tConst (Name STR ''Nat.zero'') []] \<Longrightarrow>
     sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, tConst (Name STR ''Nat.zero'') []]) = sem M \<sigma> \<rho> z"
  and nat_rec_succ_ok:
    "s_const C (Name STR ''Nat.rec'') = Some (ps, cty) \<Longrightarrow> length us = length ps \<Longrightarrow>
     sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) pn] \<Longrightarrow>
     sem M \<sigma> \<rho> pn \<in> elts (sem M \<sigma> \<rho> (tConst (Name STR ''Nat'') [])) \<Longrightarrow>
     sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) pn]) =
     sem M \<sigma> \<rho> (tApps s [pn, tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, pn]])"
  and eq_rec_ok:
    "s_const C (Name STR ''Eq.rec'') = Some (ps, cty) \<Longrightarrow> length us = length ps \<Longrightarrow> length as = 6 \<Longrightarrow>
     sem_spine M \<sigma> \<rho> (tInstL ps us cty) as \<Longrightarrow>
     sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Eq.rec'') us) as) = sem M \<sigma> \<rho> (as ! 3)"
  and proj_ty_ok:
    "s_struct C S = Some (ctor, np, nf) \<Longrightarrow> s_const C ctor = Some (ps, cty) \<Longrightarrow>
     length us = length ps \<Longrightarrow> length as = np \<Longrightarrow> i < nf \<Longrightarrow>
     tforalls as (tInstL ps us cty) = Some T \<Longrightarrow> tproj_type S s 0 i T = Some \<tau> \<Longrightarrow>
     sem M \<sigma> \<rho> s \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as)) \<Longrightarrow>
     m_proj M S i (sem M \<sigma> \<rho> s) \<in> elts (sem M \<sigma> \<rho> \<tau>)"
  and proj_red_ok:
    "s_struct C S = Some (ctor, np, nf) \<Longrightarrow> s_const C ctor = Some (ps, cty) \<Longrightarrow>
     length us = length ps \<Longrightarrow> length as = np + nf \<Longrightarrow> i < nf \<Longrightarrow>
     sem_spine M \<sigma> \<rho> (tInstL ps us cty) as \<Longrightarrow>
     m_proj M S i (sem M \<sigma> \<rho> (tApps (tConst ctor us) as)) = sem M \<sigma> \<rho> (as ! (np + i))"
  and struct_eta_ok:
    "s_struct C S = Some (ctor, np, nf) \<Longrightarrow> s_const C ctor = Some (ps, cty) \<Longrightarrow>
     length us = length ps \<Longrightarrow> length as = np \<Longrightarrow> length us' = length ps \<Longrightarrow> length as' = np \<Longrightarrow>
     x \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as)) \<Longrightarrow>
     y \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us') as')) \<Longrightarrow>
     (\<And>i. i < nf \<Longrightarrow> m_proj M S i x = m_proj M S i y) \<Longrightarrow> x = y"

section \<open>What a sound answer is\<close>

fun sound_ans :: "model \<Rightarrow> req \<Rightarrow> resp \<Rightarrow> bool" where
  "sound_ans M (RInfer \<Gamma> e) (PTm \<tau>) =
     (\<forall>\<sigma> \<rho>. ctxs M \<sigma> \<rho> \<Gamma> \<longrightarrow> sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>))"
| "sound_ans M (RSort \<Gamma> T) (PLvl u) =
     (\<forall>\<sigma> \<rho>. ctxs M \<sigma> \<rho> \<Gamma> \<longrightarrow> sem M \<sigma> \<rho> T \<in> elts (sortV (evalL \<sigma> u)))"
| "sound_ans M (RDefeq \<Gamma> a b) (PBool t) =
     (t \<longrightarrow> (\<forall>\<sigma> \<rho>. ctxs M \<sigma> \<rho> \<Gamma> \<longrightarrow> sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b))"
| "sound_ans M (RWhnf d \<Gamma> e) (PTm e') =
     (\<forall>\<sigma> \<rho>. ctxs M \<sigma> \<rho> \<Gamma> \<longrightarrow> sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> e')"
| "sound_ans M (RNat \<Gamma> e) (PTm e') =
     (\<forall>\<sigma> \<rho>. ctxs M \<sigma> \<rho> \<Gamma> \<longrightarrow> sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> e')"
| "sound_ans M _ _ = True"

section \<open>Sequencing\<close>

lemma bindT_E:
  assumes "bindT m g = Some y"
  obtains t where "m = Some (PTm t)" "g t = Some y" | "y = PFail"
  using assms unfolding bindT_def by (auto split: Option.bind_splits resp.splits)

lemma bindL_E:
  assumes "bindL m g = Some y"
  obtains l where "m = Some (PLvl l)" "g l = Some y" | "y = PFail"
  using assms unfolding bindL_def by (auto split: Option.bind_splits resp.splits)

lemma andB_yes: "andB m g = yes \<Longrightarrow> m = yes \<and> g () = yes"
  unfolding andB_def by (auto split: Option.bind_splits if_splits)

lemma orB_yes: "orB m g = yes \<Longrightarrow> m = yes \<or> g () = yes"
  unfolding orB_def by (auto split: Option.bind_splits if_splits)

section \<open>One step is sound if the recursive calls are\<close>

context smodel
begin

context
  fixes k :: chk
  assumes K: "\<And>r y. k r = Some y \<Longrightarrow> sound_ans M r y"
begin

lemma K_infer:
  "k (RInfer \<Gamma> e) = Some (PTm \<tau>) \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
  using K[of "RInfer \<Gamma> e" "PTm \<tau>"] by simp

lemma K_sort:
  "k (RSort \<Gamma> T) = Some (PLvl u) \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> T \<in> elts (sortV (evalL \<sigma> u))"
  using K[of "RSort \<Gamma> T" "PLvl u"] by simp

lemma K_defeq:
  "k (RDefeq \<Gamma> a b) = yes \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
  using K[of "RDefeq \<Gamma> a b" "PBool True"] by simp

lemma K_whnf:
  "k (RWhnf d \<Gamma> e) = Some (PTm e') \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> e'"
  using K[of "RWhnf d \<Gamma> e" "PTm e'"] by simp

lemma K_nat:
  "k (RNat \<Gamma> e) = Some (PTm e') \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> e'"
  using K[of "RNat \<Gamma> e" "PTm e'"] by simp

subsection \<open>Inference\<close>

lemma s_check_sound:
  "s_check k \<Gamma> e A = yes \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> A)"
  unfolding s_check_def
  by (elim bindT_E; simp split: if_splits) (metis K_infer K_defeq)+

lemma s_as_pi_sound:
  "s_as_pi k \<Gamma> F = Some (PTm P) \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem M \<sigma> \<rho> F = sem M \<sigma> \<rho> P"
  unfolding s_as_pi_def by (auto split: view.splits dest: K_whnf)

lemma s_spine_sound:
  "s_spine k \<Gamma> T as = yes \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> sem_spine M \<sigma> \<rho> T as"
  by (induction as arbitrary: T) (auto split: view.splits dest!: andB_yes dest: s_check_sound)

lemma infer_fvar:
  assumes "tview e = VFVar x" "s_infer C k \<Gamma> e = Some (PTm \<tau>)" "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from assms(1,2) have "ctx_ty \<Gamma> x = Some \<tau>"
    by (auto simp: s_infer_def split: option.splits)
  with assms(3) tview_eqs(1)[OF assms(1)] show ?thesis by (simp add: ctxs_lookup)
qed

lemma infer_sort:
  assumes "tview e = VSort u" "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from assms have "\<tau> = tSort (level.Succ u)" by (simp add: s_infer_def)
  with tview_eqs(2)[OF assms(1)] show ?thesis by (simp add: sortV_in_Suc)
qed

lemma infer_const:
  assumes "tview e = VConst c us" "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from assms obtain ps \<tau>0 where "s_const C c = Some (ps, \<tau>0)" "length us = length ps"
    "\<tau> = tInstL ps us \<tau>0"
    by (auto simp: s_infer_def split: option.splits if_splits)
  with tview_eqs(3)[OF assms(1)] const_ok[of c ps \<tau>0 us \<sigma> \<rho>] show ?thesis
    by (simp add: sem_tInstL)
qed

lemma infer_app:
  assumes e: "tview e = VApp f a" and r: "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
    and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from r obtain F P A B A' where F: "k (RInfer \<Gamma> f) = Some (PTm F)"
    and P: "s_as_pi k \<Gamma> F = Some (PTm P)" and PV: "tview P = VPi A B"
    and A': "k (RInfer \<Gamma> a) = Some (PTm A')" and eq: "A' = A \<or> k (RDefeq \<Gamma> A' A) = yes"
    and \<tau>: "\<tau> = bopen B a"
    by (auto simp: s_infer_def e elim!: bindT_E split: view.splits if_splits Option.bind_splits)
  from K_infer[OF F c] s_as_pi_sound[OF P c] tview_eqs(6)[OF PV]
  have "sem M \<sigma> \<rho> f \<in> elts (aPi (sem M \<sigma> \<rho> A) (semb M \<sigma> \<rho> B))" by simp
  moreover from eq K_infer[OF A' c] K_defeq[OF _ c]
  have "sem M \<sigma> \<rho> a \<in> elts (sem M \<sigma> \<rho> A)" by auto
  ultimately show ?thesis using \<tau> tview_eqs(4)[OF e] by (simp add: aPi_D)
qed

lemma infer_lam:
  assumes e: "tview e = VLam A b" and r: "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
    and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  define x where "x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))"
  from r obtain \<tau>0 where b: "k (RInfer (cext x A \<Gamma>) (bopen b (tFVar x))) = Some (PTm \<tau>0)"
    and \<tau>: "\<tau> = tPi A (bclose x \<tau>0)"
    by (auto simp: s_infer_def e Let_def x_def elim!: bindT_E)
  have bx: "bMaxFV b < x"
    using tfresh_gt[of "max (tMaxFV A) (bMaxFV b)" \<Gamma>] unfolding x_def by simp
  have "semb M \<sigma> \<rho> b v \<in> elts (sem M \<sigma> (\<rho>(x := v)) \<tau>0)" if v: "v \<in> elts (sem M \<sigma> \<rho> A)" for v
  proof -
    have "ctxs M \<sigma> (\<rho>(x := v)) (cext x A \<Gamma>)"
      using c x_def _ v by (rule ctxs_extend) simp
    from K_infer[OF b this] show ?thesis by (simp add: semb_fresh[OF bx])
  qed
  then show ?thesis using \<tau> tview_eqs(5)[OF e] by (simp add: aPi_I)
qed

lemma infer_pi:
  assumes e: "tview e = VPi A b" and r: "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
    and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  define x where "x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))"
  from r obtain u v where A: "k (RSort \<Gamma> A) = Some (PLvl u)"
    and b: "k (RSort (cext x A \<Gamma>) (bopen b (tFVar x))) = Some (PLvl v)"
    and \<tau>: "\<tau> = tSort (level.IMax u v)"
    by (auto simp: s_infer_def e Let_def x_def elim!: bindL_E)
  have bx: "bMaxFV b < x"
    using tfresh_gt[of "max (tMaxFV A) (bMaxFV b)" \<Gamma>] unfolding x_def by simp
  have "semb M \<sigma> \<rho> b w \<in> elts (sortV (evalL \<sigma> v))" if w: "w \<in> elts (sem M \<sigma> \<rho> A)" for w
  proof -
    have "ctxs M \<sigma> (\<rho>(x := w)) (cext x A \<Gamma>)"
      using c x_def _ w by (rule ctxs_extend) simp
    from K_sort[OF b this] show ?thesis by (simp add: semb_fresh[OF bx])
  qed
  from sortV_Pi[OF K_sort[OF A c] this] \<tau> tview_eqs(6)[OF e] show ?thesis by simp
qed

lemma infer_let:
  assumes e: "tview e = VLet A v b nd" and r: "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
    and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from r have "k (RInfer \<Gamma> (bopen b v)) = Some (PTm \<tau>)" by (simp add: s_infer_def e)
  from K_infer[OF this c] tview_eqs(7)[OF e] show ?thesis by simp
qed

lemma infer_lit:
  assumes e: "tview e = VLit l" and r: "s_infer C k \<Gamma> e = Some (PTm \<tau>)"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from r obtain n where "l = literal.Nat n" "\<tau> = tConst (Name STR ''Nat'') []"
    by (auto simp: s_infer_def e split: literal.splits)
  with tview_eqs(8)[OF e] nat_lit_ok[of n] show ?thesis by simp
qed

lemma infer_proj:
  assumes r: "s_infer_proj C k \<Gamma> S i s = Some (PTm \<tau>)" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "m_proj M S i (sem M \<sigma> \<rho> s) \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof -
  from r obtain T0' T0 h as us ctor np nf ps cty T where T0': "k (RInfer \<Gamma> s) = Some (PTm T0')"
    and T0: "k (RWhnf True \<Gamma> T0') = Some (PTm T0)" and sp: "tspine T0 = (h, as)"
    and h: "tview h = VConst S us" and st: "s_struct C S = Some (ctor, np, nf)"
    and ct: "s_const C ctor = Some (ps, cty)"
    and len: "length us = length ps" "length as = np" "i < nf"
    and T: "tforalls as (tInstL ps us cty) = Some T" and \<tau>: "tproj_type S s 0 i T = Some \<tau>"
    by (auto simp: s_infer_proj_def elim!: bindT_E
        split: prod.splits view.splits option.splits if_splits)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] have "T0 = tApps (tConst S us) as" by simp
  with K_infer[OF T0' c] K_whnf[OF T0 c]
  have "sem M \<sigma> \<rho> s \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))" by simp
  from proj_ty_ok[OF st ct len T \<tau> this] show ?thesis .
qed

lemma s_infer_sound:
  assumes "s_infer C k \<Gamma> e = Some (PTm \<tau>)" "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> \<tau>)"
proof (cases "tview e")
  case (VProj S i s)
  with assms(1) have "s_infer_proj C k \<Gamma> S i s = Some (PTm \<tau>)" by (simp add: s_infer_def)
  from infer_proj[OF this assms(2)] tview_eqs(9)[OF VProj] show ?thesis by simp
next
  case VBad
  then show ?thesis by simp
qed (use assms in \<open>auto intro: infer_fvar infer_sort infer_const infer_app infer_lam infer_pi
      infer_let infer_lit\<close>)

lemma s_sort_sound:
  assumes "s_sort k \<Gamma> T = Some (PLvl u)" "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> T \<in> elts (sortV (evalL \<sigma> u))"
proof -
  from assms(1) obtain S S' where S: "k (RInfer \<Gamma> T) = Some (PTm S)"
    and 3: "(case tview S of VSort u \<Rightarrow> Some (PTm S) | _ \<Rightarrow> k (RWhnf True \<Gamma> S)) = Some (PTm S')"
    and 4: "(case tview S' of VSort u' \<Rightarrow> Some (PLvl u') | _ \<Rightarrow> failed) = Some (PLvl u)"
    unfolding s_sort_def by (elim bindT_E) auto
  from 4 have u: "tview S' = VSort u" by (auto split: view.splits)
  from 3 have S': "S' = S \<or> k (RWhnf True \<Gamma> S) = Some (PTm S')"
    by (auto split: view.splits)
  from S' K_whnf[OF _ assms(2)] have "sem M \<sigma> \<rho> S = sem M \<sigma> \<rho> S'" by auto
  with K_infer[OF S assms(2)] tview_eqs(2)[OF u] show ?thesis by simp
qed

subsection \<open>Normalisation\<close>

lemma andB_tm: "andB m g = Some (PTm r) \<Longrightarrow> m = yes \<and> g () = Some (PTm r)"
  unfolding andB_def by (auto split: Option.bind_splits if_splits)

lemma sem_tApps_update:
  "m < length as \<Longrightarrow> sem M \<sigma> \<rho> (as ! m) = sem M \<sigma> \<rho> a' \<Longrightarrow>
   sem M \<sigma> \<rho> (tApps h (as[m := a'])) = sem M \<sigma> \<rho> (tApps h as)"
  by (simp add: sem_tApps map_update) (metis length_map list_update_id nth_map)

lemma lit_ctor_sem: "sem M \<sigma> \<rho> (lit_ctor t) = sem M \<sigma> \<rho> t"
  unfolding lit_ctor_def
  by (auto simp: lit_unfold_ok split: view.splits literal.splits dest!: tview_eqs(8))

lemma s_nat_rec_sound:
  assumes r: "s_nat_rec k \<Gamma> (tInstL ps us cty) us as = Some (PTm r)"
    and ct: "s_const C (Name STR ''Nat.rec'') = Some (ps, cty)" and len: "length us = length ps"
    and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) as) = sem M \<sigma> \<rho> r"
proof -
  from r obtain mo z s mj where as: "as = [mo, z, s, mj]"
    unfolding s_nat_rec_def by (auto split: list.splits)
  note r' = r[unfolded s_nat_rec_def as]
  show ?thesis
  proof (cases "tview mj")
    case (VConst cc vs)
    with r' have mj: "tview mj = VConst (Name STR ''Nat.zero'') []"
      and sp: "s_spine k \<Gamma> (tInstL ps us cty) [mo, z, s, mj] = yes" and rz: "r = z"
      by (auto split: if_splits Option.bind_splits)
    from tview_eqs(3)[OF mj] s_spine_sound[OF sp c]
    have "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tConst (Name STR ''Nat.zero'') []]" by simp
    from nat_rec_zero_ok[OF ct len this] rz as tview_eqs(3)[OF mj] show ?thesis by simp
  next
    case (VApp f n)
    show ?thesis
    proof (cases "tview f")
      case (VConst cc vs)
      with r' VApp have f: "tview f = VConst (Name STR ''Nat.succ'') []"
        and sp: "s_spine k \<Gamma> (tInstL ps us cty) [mo, z, s, mj] = yes"
        and n: "s_check k \<Gamma> n (tConst (Name STR ''Nat'') []) = yes"
        and rr: "r = tApps s [n, tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, n]]"
        by (auto split: if_splits Option.bind_splits)
      from tview_eqs(4)[OF VApp] tview_eqs(3)[OF f]
      have mj: "mj = tApp (tConst (Name STR ''Nat.succ'') []) n" by simp
      with s_spine_sound[OF sp c]
      have "sem_spine M \<sigma> \<rho> (tInstL ps us cty) [mo, z, s, tApp (tConst (Name STR ''Nat.succ'') []) n]"
        by simp
      from nat_rec_succ_ok[OF ct len this s_check_sound[OF n c]] rr as mj show ?thesis by simp
    qed (use r' VApp in auto)
  qed (use r' in auto)
qed

text \<open>A value of a type, applied to arguments of the types of its binders.\<close>
lemma spine_inhabited:
  "sem_spine M \<sigma> \<rho> T xs \<Longrightarrow> tforalls xs T = Some B \<Longrightarrow> v \<in> elts (sem M \<sigma> \<rho> T) \<Longrightarrow>
   \<exists>w. w \<in> elts (sem M \<sigma> \<rho> B)"
proof (induction xs arbitrary: T v)
  case Nil
  then show ?case by auto
next
  case (Cons a xs)
  from Cons.prems(1) obtain A Bd where T: "tview T = VPi A Bd"
    and a: "sem M \<sigma> \<rho> a \<in> elts (sem M \<sigma> \<rho> A)" and sp: "sem_spine M \<sigma> \<rho> (bopen Bd a) xs"
    by (auto split: view.splits)
  from Cons.prems(2) T have fo: "tforalls xs (bopen Bd a) = Some B" by simp
  from Cons.prems(3) tview_eqs(6)[OF T] a
  have "aapp v (sem M \<sigma> \<rho> a) \<in> elts (sem M \<sigma> \<rho> (bopen Bd a))" by (simp add: aPi_D)
  from Cons.IH[OF sp fo this] show ?case .
qed

lemma eq_sides_sound:
  assumes "eq_sides t = Some (l, r)" "w \<in> elts (sem M \<sigma> \<rho> t)"
  shows "sem M \<sigma> \<rho> l = sem M \<sigma> \<rho> r"
proof -
  from assms(1) obtain h as u where sp: "tspine t = (h, as)"
    and h: "tview h = VConst (Name STR ''Eq'') [u]" and len: "length as = 3"
    and l: "l = as ! 1" and r: "r = as ! 2"
    unfolding eq_sides_def
    by (auto split: prod.splits view.splits if_splits simp: length_Suc_conv)
  from len obtain A where as: "as = [A, l, r]" using l r
    by (auto simp: length_Suc_conv numeral_3_eq_3)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] as have "t = tApps (tConst (Name STR ''Eq'') [u]) [A, l, r]"
    by simp
  with assms(2) show ?thesis by (auto simp: sem_tApps dest: eq_ok)
qed

lemma tLitUnfold_zero: "tLitUnfold (literal.Nat 0) = tConst (Name STR ''Nat.zero'') []"
  by transfer simp

lemma tLitUnfold_Suc:
  "tLitUnfold (literal.Nat (Suc n)) = tApp (tConst (Name STR ''Nat.succ'') []) (tLit (literal.Nat n))"
  by transfer simp

lemma nat_lit_sound: "nat_lit t = Some n \<Longrightarrow> sem M \<sigma> \<rho> t = m_lit M (literal.Nat n)"
  unfolding nat_lit_def
  using lit_unfold_ok[of \<sigma> \<rho> 0]
  by (auto simp: tLitUnfold_zero split: view.splits literal.splits if_splits
      dest!: tview_eqs(3) tview_eqs(8))

lemma s_nat_sound:
  assumes r: "s_nat k \<Gamma> e = Some (PTm t)" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> t"
proof -
  from r obtain e' where e': "k (RWhnf True \<Gamma> e) = Some (PTm e')"
    and rest: "(case nat_lit e' of
       Some n \<Rightarrow> Some (PTm (tLit (literal.Nat n)))
     | None \<Rightarrow> (case tview e' of
           VApp f b \<Rightarrow> (case tview f of
               VConst c us \<Rightarrow>
                 if c = (Name STR ''Nat.succ'') \<and> us = [] then
                   bindT (k (RNat \<Gamma> b)) (\<lambda>l.
                     (case nat_lit l of
                       Some n \<Rightarrow> Some (PTm (tLit (literal.Nat (Suc n))))
                     | None \<Rightarrow> failed))
                 else failed
             | _ \<Rightarrow> failed)
         | _ \<Rightarrow> failed)) = Some (PTm t)"
    unfolding s_nat_def by (auto elim!: bindT_E split: if_splits)
  show ?thesis
  proof (cases "nat_lit e'")
    case (Some n)
    with rest have "t = tLit (literal.Nat n)" by simp
    with K_whnf[OF e' c] nat_lit_sound[OF Some] show ?thesis by simp
  next
    case None
    with rest obtain f b l n where v: "tview e' = VApp f b"
      and f: "tview f = VConst (Name STR ''Nat.succ'') []"
      and l: "k (RNat \<Gamma> b) = Some (PTm l)" and n: "nat_lit l = Some n"
      and t: "t = tLit (literal.Nat (Suc n))"
      by (auto split: view.splits option.splits if_splits elim!: bindT_E)
    from K_nat[OF l c] nat_lit_sound[OF n] have "sem M \<sigma> \<rho> b = m_lit M (literal.Nat n)" by simp
    with lit_unfold_ok[of \<sigma> \<rho> "Suc n"] tview_eqs(4)[OF v] tview_eqs(3)[OF f] t K_whnf[OF e' c]
    show ?thesis by (simp add: tLitUnfold_Suc)
  qed
qed

lemma s_nateqn_red_sound:
  assumes r: "s_nateqn_red C k \<Gamma> c E m n = Some (PTm t)" and cx: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> (tApps (tConst c []) [tLit (literal.Nat m), tLit (literal.Nat n)]) = sem M \<sigma> \<rho> t"
proof -
  let ?as = "[tLit (literal.Nat m), tLit (literal.Nat n)]"
  from r obtain tyE body l
    where E: "s_const C E = Some ([], tyE)"
      and sp: "s_spine k \<Gamma> (tInstL [] [] tyE) ?as = yes"
      and fo: "tforalls ?as (tInstL [] [] tyE) = Some body"
      and es: "eq_sides body = Some (l, t)"
      and de: "k (RDefeq \<Gamma> (tApps (tConst c []) ?as) l) = yes"
    unfolding s_nateqn_red_def
    by (auto split: option.splits prod.splits if_splits Option.bind_splits)
  have "sem M \<sigma> \<rho> (tApps (tConst c []) ?as) = sem M \<sigma> \<rho> l" by (rule K_defeq[OF de cx])
  also have "\<dots> = sem M \<sigma> \<rho> t"
  proof -
    from const_ok[OF E, of "[]" \<sigma> \<rho>]
    have "m_const M E (map (evalL \<sigma>) []) \<in> elts (sem M \<sigma> \<rho> (tInstL [] [] tyE))"
      by (simp add: sem_tInstL)
    from spine_inhabited[OF s_spine_sound[OF sp cx] fo this]
    obtain w where "w \<in> elts (sem M \<sigma> \<rho> body)" by blast
    from eq_sides_sound[OF es this] show ?thesis .
  qed
  finally show ?thesis .
qed

lemma s_natop_red_sound:
  assumes r: "s_natop_red C k \<Gamma> f b = Some (PTm t)" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "aapp (sem M \<sigma> \<rho> f) (sem M \<sigma> \<rho> b) = sem M \<sigma> \<rho> t"
proof -
  from r obtain g a cn fn a' b' m n where f: "tview f = VApp g a" and g: "tview g = VConst cn []"
    and fn: "s_natop C cn = Some fn"
    and a': "k (RNat \<Gamma> a) = Some (PTm a')" and b': "k (RNat \<Gamma> b) = Some (PTm b')"
    and m: "nat_lit a' = Some m" and n: "nat_lit b' = Some n"
    and t: "(case fn of FOp opr \<Rightarrow> Some (PTm (tLit (literal.Nat (nat_op opr m n))))
        | FEqn E \<Rightarrow> s_nateqn_red C k \<Gamma> cn E m n) = Some (PTm t)"
    unfolding s_natop_red_def
    by (auto split: view.splits option.splits if_splits elim!: bindT_E)
  from K_nat[OF a' c] nat_lit_sound[OF m] have sa: "sem M \<sigma> \<rho> a = m_lit M (literal.Nat m)" by simp
  from K_nat[OF b' c] nat_lit_sound[OF n] have sb: "sem M \<sigma> \<rho> b = m_lit M (literal.Nat n)"
    by simp
  show ?thesis
  proof (cases fn)
    case (FOp opr)
    with sa sb show ?thesis
      using tview_eqs(4)[OF f] tview_eqs(3)[OF g] natop_ok[OF fn[unfolded FOp], of m n] t by auto
  next
    case (FEqn E)
    with t have "s_nateqn_red C k \<Gamma> cn E m n = Some (PTm t)" by simp
    from s_nateqn_red_sound[OF this c] sa sb show ?thesis
      using tview_eqs(4)[OF f] tview_eqs(3)[OF g] by (simp add: sem_tApps)
  qed
qed

lemma s_eqs_sound:
  assumes "s_eqs k \<Gamma> ps = yes" and cx: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "\<forall>(a, b) \<in> list.set ps. sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
  using assms(1)
proof (induction ps)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain a b where p: "p = (a, b)" by (cases p)
  show ?case
  proof (cases "a = b")
    case True
    with Cons p show ?thesis by simp
  next
    case False
    with Cons.prems p have d: "k (RDefeq \<Gamma> a b) = yes" and r: "s_eqs k \<Gamma> ps = yes"
      by (auto split: Option.bind_splits if_splits)
    from K_defeq[OF d cx] Cons.IH[OF r] p show ?thesis by simp
  qed
qed

lemma s_rule_lhs_sound:
  assumes r: "s_rule_lhs k \<Gamma> c us ps mj l = yes" and cx: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> (tApps (tConst c us) (ps @ [mj])) = sem M \<sigma> \<rho> l"
proof (cases "tspine l")
  case (Pair h las)
  show ?thesis
  proof (cases "h = tConst c us \<and> length las = Suc (length ps)")
    case True
    with r Pair have e: "s_eqs k \<Gamma> (zip (ps @ [mj]) las) = yes" by (simp add: s_rule_lhs_def)
    from True have len: "length (ps @ [mj]) = length las" by simp
    have "map (sem M \<sigma> \<rho>) (ps @ [mj]) = map (sem M \<sigma> \<rho>) las"
    proof (rule nth_equalityI)
      show "length (map (sem M \<sigma> \<rho>) (ps @ [mj])) = length (map (sem M \<sigma> \<rho>) las)" using len by simp
    next
      fix i assume "i < length (map (sem M \<sigma> \<rho>) (ps @ [mj]))"
      with len have i: "i < length (ps @ [mj])" "i < length las" by simp_all
      then have "((ps @ [mj]) ! i, las ! i) \<in> list.set (zip (ps @ [mj]) las)"
        by (metis in_set_conv_nth length_zip min_less_iff_conj nth_zip)
      with s_eqs_sound[OF e cx] have "sem M \<sigma> \<rho> ((ps @ [mj]) ! i) = sem M \<sigma> \<rho> (las ! i)" by blast
      with i show "map (sem M \<sigma> \<rho>) (ps @ [mj]) ! i = map (sem M \<sigma> \<rho>) las ! i"
        by (metis nth_map)
    qed
    moreover from tspine_eq[OF Pair] True have "l = tApps (tConst c us) las" by simp
    ultimately show ?thesis by (simp add: sem_tApps)
  next
    case False
    with r Pair have "k (RDefeq \<Gamma> (tApps (tConst c us) (ps @ [mj])) l) = yes"
      by (simp add: s_rule_lhs_def)
    from K_defeq[OF this cx] show ?thesis .
  qed
qed

lemma s_rule_red_sound:
  assumes r: "s_rule_red C k \<Gamma> c us as = Some (PTm t)" and cx: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> (tApps (tConst c us) as) = sem M \<sigma> \<rho> t"
proof -
  from r obtain n mj xs E psE tyE body l
    where len: "length as = Suc n"
      and mj: "k (RWhnf True \<Gamma> (as ! n)) = Some (PTm mj)"
      and E: "s_const C E = Some (psE, tyE)" and lus: "length us = length psE"
      and sp: "s_spine k \<Gamma> (tInstL psE us tyE) xs = yes"
      and fo: "tforalls xs (tInstL psE us tyE) = Some body"
      and es: "eq_sides body = Some (l, t)"
      and de: "s_rule_lhs k \<Gamma> c us (take n as) mj l = yes"
    unfolding s_rule_red_def
    by (auto split: option.splits prod.splits view.splits if_splits Option.bind_splits
        elim!: bindT_E)
  from len have as: "as = take n as @ [as ! n]"
    by (metis lessI take_Suc_conv_app_nth take_all order_refl)
  have "sem M \<sigma> \<rho> (tApps (tConst c us) as) = sem M \<sigma> \<rho> (tApps (tConst c us) (take n as @ [mj]))"
    using K_whnf[OF mj cx] by (subst as) (simp add: sem_tApps)
  also have "\<dots> = sem M \<sigma> \<rho> l" by (rule s_rule_lhs_sound[OF de cx])
  also have "\<dots> = sem M \<sigma> \<rho> t"
  proof -
    from const_ok[OF E lus, of \<sigma> \<rho>]
    have "m_const M E (map (evalL \<sigma>) us) \<in> elts (sem M \<sigma> \<rho> (tInstL psE us tyE))"
      by (simp add: sem_tInstL)
    from spine_inhabited[OF s_spine_sound[OF sp cx] fo this]
    obtain w where "w \<in> elts (sem M \<sigma> \<rho> body)" by blast
    from eq_sides_sound[OF es this] show ?thesis .
  qed
  finally show ?thesis .
qed

lemma s_rule_app_sound:
  assumes r: "s_rule_app C k \<Gamma> e = Some (PTm t)" and cx: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> t"
proof -
  from r obtain h as c us where sp: "tspine e = (h, as)" and h: "tview h = VConst c us"
    and rr: "s_rule_red C k \<Gamma> c us as = Some (PTm t)"
    unfolding s_rule_app_def by (auto split: prod.splits view.splits)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] s_rule_red_sound[OF rr cx] show ?thesis by simp
qed

lemma s_iota_sound:
  assumes r: "s_iota C k \<Gamma> t = Some (PTm r)" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> t = sem M \<sigma> \<rho> r"
proof -
  from r obtain h as cn us ps cty where sp: "tspine t = (h, as)" and h: "tview h = VConst cn us"
    and ct: "s_const C cn = Some (ps, cty)" and len: "length us = length ps"
    unfolding s_iota_def
    by (auto split: prod.splits view.splits option.splits if_splits)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] have t: "t = tApps (tConst cn us) as" by simp
  show ?thesis
  proof (cases "cn = (Name STR ''Nat.rec'') \<and> length as = 4")
    case True
    with r sp h ct len obtain mj where mj: "k (RWhnf True \<Gamma> (as ! 3)) = Some (PTm mj)"
      and nr: "s_nat_rec k \<Gamma> (tInstL ps us cty) us (as[3 := lit_ctor mj]) = Some (PTm r)"
      unfolding s_iota_def by (auto elim!: bindT_E)
    from s_nat_rec_sound[OF nr _ len c] ct True
    have "sem M \<sigma> \<rho> (tApps (tConst (Name STR ''Nat.rec'') us) (as[3 := lit_ctor mj])) = sem M \<sigma> \<rho> r" by simp
    moreover have "sem M \<sigma> \<rho> (as ! 3) = sem M \<sigma> \<rho> (lit_ctor mj)"
      using K_whnf[OF mj c] by (simp add: lit_ctor_sem)
    ultimately show ?thesis using t True by (simp add: sem_tApps_update)
  next
    case nn: False
    show ?thesis
    proof (cases "cn = (Name STR ''Eq.rec'') \<and> length as = 6")
      case True
      with r sp h ct len nn have e: "s_spine k \<Gamma> (tInstL ps us cty) as = yes" "r = as ! 3"
        unfolding s_iota_def by (auto split: Option.bind_splits if_splits)
      from eq_rec_ok[OF _ len _ s_spine_sound[OF e(1) c]] ct True e(2) t show ?thesis by simp
    next
      case False
      with r sp h ct len nn have False
        unfolding s_iota_def by (auto split: if_splits)
      then show ?thesis ..
    qed
  qed
qed

lemma s_proj_red_sound:
  assumes r: "s_proj_red C k \<Gamma> S i s = Some (PTm r)" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "m_proj M S i (sem M \<sigma> \<rho> s) = sem M \<sigma> \<rho> r"
proof -
  from r obtain h as us ctor np nf ps cty where sp: "tspine s = (h, as)"
    and h: "tview h = VConst ctor us" and st: "s_struct C S = Some (ctor, np, nf)"
    and ct: "s_const C ctor = Some (ps, cty)"
    and len: "length us = length ps" "length as = np + nf" "i < nf"
    and spn: "s_spine k \<Gamma> (tInstL ps us cty) as = yes" and r: "r = as ! (np + i)"
    unfolding s_proj_red_def
    by (auto split: prod.splits view.splits option.splits if_splits Option.bind_splits)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] have "s = tApps (tConst ctor us) as" by simp
  with proj_red_ok[OF st ct len s_spine_sound[OF spn c]] r show ?thesis by simp
qed

lemma tunfold_sound: "tunfold C t = Some t' \<Longrightarrow> sem M \<sigma> \<rho> t = sem M \<sigma> \<rho> t'"
proof -
  assume "tunfold C t = Some t'"
  then obtain h as cn us ps v hh where sp: "tspine t = (h, as)" and h: "tview h = VConst cn us"
    and df: "s_defn C cn = Some (ps, v, hh)" and len: "length us = length ps"
    and t': "t' = tApps (tInstL ps us v) as"
    unfolding tunfold_def s_unf_def by (auto split: prod.splits view.splits option.splits if_splits)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] have "t = tApps (tConst cn us) as" by simp
  with defn_ok[OF df len, of \<sigma> \<rho>] t' show ?thesis by (simp add: sem_tApps sem_tInstL)
qed

lemma whnf_app:
  assumes f': "k (RWhnf False \<Gamma> f) = Some (PTm f')"
    and r: "(case tview f' of
          VLam A b \<Rightarrow> Option.bind (s_check k \<Gamma> a A) (\<lambda>r.
            if r = PBool True then k (RWhnf d \<Gamma> (bopen b a)) else Some (PTm (tApp f' a)))
        | _ \<Rightarrow>
            if f' \<noteq> f then k (RWhnf d \<Gamma> (tApp f' a)) else
            Option.bind (s_iota C k \<Gamma> (tApp f' a)) (\<lambda>r.
            (case r of
              PTm t \<Rightarrow> k (RWhnf d \<Gamma> t)
            | _ \<Rightarrow>
                if d then
                  (case tunfold C e of Some t \<Rightarrow> k (RWhnf d \<Gamma> t) | None \<Rightarrow> Some (PTm e))
                else Some (PTm e)))) = Some (PTm e')"
    and e: "sem M \<sigma> \<rho> e = aapp (sem M \<sigma> \<rho> f) (sem M \<sigma> \<rho> a)"
    and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> e'"
proof (cases "\<exists>A b. tview f' = VLam A b")
  case True
  then obtain A b where lam: "tview f' = VLam A b" by blast
  with r have "(s_check k \<Gamma> a A = yes \<and> k (RWhnf d \<Gamma> (bopen b a)) = Some (PTm e')) \<or>
      e' = tApp f' a"
    by (auto split: Option.bind_splits if_splits)
  then show ?thesis
  proof
    assume *: "s_check k \<Gamma> a A = yes \<and> k (RWhnf d \<Gamma> (bopen b a)) = Some (PTm e')"
    from s_check_sound[OF conjunct1[OF *] c]
    have "aapp (sem M \<sigma> \<rho> f') (sem M \<sigma> \<rho> a) = sem M \<sigma> \<rho> (bopen b a)"
      using tview_eqs(5)[OF lam] by simp
    with K_whnf[OF f' c] K_whnf[OF conjunct2[OF *] c] e show ?thesis by simp
  next
    assume "e' = tApp f' a"
    with K_whnf[OF f' c] e show ?thesis by simp
  qed
next
  case False
  with r have "(f' \<noteq> f \<and> k (RWhnf d \<Gamma> (tApp f' a)) = Some (PTm e')) \<or>
      (\<exists>t. s_iota C k \<Gamma> (tApp f' a) = Some (PTm t) \<and> k (RWhnf d \<Gamma> t) = Some (PTm e')) \<or>
      (\<exists>t. tunfold C e = Some t \<and> k (RWhnf d \<Gamma> t) = Some (PTm e')) \<or>
      e' = e"
    by (cases "tview f'") (auto split: Option.bind_splits resp.splits if_splits option.splits)
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "k (RWhnf d \<Gamma> (tApp f' a)) = Some (PTm e')"
    from K_whnf[OF this c] K_whnf[OF f' c] e show ?thesis by simp
  next
    fix t assume t: "s_iota C k \<Gamma> (tApp f' a) = Some (PTm t)"
      and e': "k (RWhnf d \<Gamma> t) = Some (PTm e')"
    from s_iota_sound[OF t c] K_whnf[OF e' c] K_whnf[OF f' c] e show ?thesis by simp
  next
    fix t assume t: "tunfold C e = Some t" and e': "k (RWhnf d \<Gamma> t) = Some (PTm e')"
    from tunfold_sound[OF t] K_whnf[OF e' c] show ?thesis by simp
  qed simp
qed

lemma s_whnf_sound:
  assumes r: "s_whnf C k d \<Gamma> e = Some (PTm e')" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> e'"
proof (cases "tview e")
  case (VApp f a)
  from r consider (op) t where "s_natop_red C k \<Gamma> f a = Some (PTm t)"
      "k (RWhnf d \<Gamma> t) = Some (PTm e')"
    | (rule) t where "s_rule_app C k \<Gamma> e = Some (PTm t)" "k (RWhnf d \<Gamma> t) = Some (PTm e')"
    | (other) f' where "k (RWhnf False \<Gamma> f) = Some (PTm f')"
      "(case tview f' of
          VLam A b \<Rightarrow> Option.bind (s_check k \<Gamma> a A) (\<lambda>r.
            if r = PBool True then k (RWhnf d \<Gamma> (bopen b a)) else Some (PTm (tApp f' a)))
        | _ \<Rightarrow>
            if f' \<noteq> f then k (RWhnf d \<Gamma> (tApp f' a)) else
            Option.bind (s_iota C k \<Gamma> (tApp f' a)) (\<lambda>r.
            (case r of
              PTm t \<Rightarrow> k (RWhnf d \<Gamma> t)
            | _ \<Rightarrow>
                if d then
                  (case tunfold C e of Some t \<Rightarrow> k (RWhnf d \<Gamma> t) | None \<Rightarrow> Some (PTm e))
                else Some (PTm e)))) = Some (PTm e')"
    unfolding s_whnf_def VApp by (auto elim!: bindT_E split: Option.bind_splits resp.splits)
  then show ?thesis
  proof cases
    case (op t)
    from s_natop_red_sound[OF op(1) c] K_whnf[OF op(2) c] tview_eqs(4)[OF VApp] show ?thesis
      by simp
  next
    case (rule t)
    from s_rule_app_sound[OF rule(1) c] K_whnf[OF rule(2) c] show ?thesis by simp
  next
    case (other f')
    from tview_eqs(4)[OF VApp] have "sem M \<sigma> \<rho> e = aapp (sem M \<sigma> \<rho> f) (sem M \<sigma> \<rho> a)" by simp
    from whnf_app[OF other this c] show ?thesis .
  qed
next
  case (VLet A v b nd)
  with r have "k (RWhnf d \<Gamma> (bopen b v)) = Some (PTm e')" by (simp add: s_whnf_def)
  from K_whnf[OF this c] tview_eqs(7)[OF VLet] show ?thesis by simp
next
  case (VProj S i s)
  from r obtain s' where s': "k (RWhnf True \<Gamma> s) = Some (PTm s')"
    and 2: "(\<exists>t. s_proj_red C k \<Gamma> S i s' = Some (PTm t) \<and> k (RWhnf d \<Gamma> t) = Some (PTm e')) \<or>
        e' = tProj S i s'"
    unfolding s_whnf_def VProj
    by (auto elim!: bindT_E split: Option.bind_splits resp.splits)
  from 2 show ?thesis
  proof
    assume "\<exists>t. s_proj_red C k \<Gamma> S i s' = Some (PTm t) \<and> k (RWhnf d \<Gamma> t) = Some (PTm e')"
    then obtain t where t: "s_proj_red C k \<Gamma> S i s' = Some (PTm t)"
      and e': "k (RWhnf d \<Gamma> t) = Some (PTm e')" by blast
    from s_proj_red_sound[OF t c] K_whnf[OF e' c] K_whnf[OF s' c] tview_eqs(9)[OF VProj]
    show ?thesis by simp
  next
    assume "e' = tProj S i s'"
    with K_whnf[OF s' c] tview_eqs(9)[OF VProj] show ?thesis by simp
  qed
next
  case (VConst cn us)
  from r have "e' = e \<or> (\<exists>ps v h. s_defn C cn = Some (ps, v, h) \<and> length us = length ps \<and>
      k (RWhnf d \<Gamma> (tInstL ps us v)) = Some (PTm e'))"
    unfolding s_whnf_def s_unf_def VConst by (auto split: if_splits option.splits)
  then show ?thesis
  proof
    assume "\<exists>ps v h. s_defn C cn = Some (ps, v, h) \<and> length us = length ps \<and>
      k (RWhnf d \<Gamma> (tInstL ps us v)) = Some (PTm e')"
    then obtain ps v h where df: "s_defn C cn = Some (ps, v, h)" and len: "length us = length ps"
      and e': "k (RWhnf d \<Gamma> (tInstL ps us v)) = Some (PTm e')" by blast
    from defn_ok[OF df len, of \<sigma> \<rho>] K_whnf[OF e' c] tview_eqs(3)[OF VConst]
    show ?thesis by (simp add: sem_tInstL)
  qed simp
qed (use r in \<open>auto simp: s_whnf_def\<close>)

subsection \<open>Definitional equality\<close>

lemma levels_eq: "list_all2 equivL_dec us vs \<Longrightarrow> map (evalL \<sigma>) us = map (evalL \<sigma>) vs"
  by (induction rule: list_all2_induct) (auto dest: equivL_dec_sound simp: equivL_def)

lemma s_irrel_sound:
  assumes r: "s_irrel k \<Gamma> a b = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof -
  from r obtain P l P' where P: "k (RInfer \<Gamma> a) = Some (PTm P)"
    and l: "k (RSort \<Gamma> P) = Some (PLvl l)" and z: "equivL_dec l level.Zero"
    and P': "k (RInfer \<Gamma> b) = Some (PTm P')" and eq: "P' = P \<or> k (RDefeq \<Gamma> P' P) = yes"
    unfolding s_irrel_def by (auto elim!: bindT_E bindL_E split: if_splits)
  from equivL_dec_sound[OF z] have "evalL \<sigma> l = 0" by (simp add: equivL_def)
  with K_sort[OF l c] have "sem M \<sigma> \<rho> P \<in> elts Props" by (simp add: sortV_def)
  moreover note a = K_infer[OF P c]
  ultimately have one: "sem M \<sigma> \<rho> P = 1" by auto
  from eq K_defeq[OF _ c] have "sem M \<sigma> \<rho> P' = sem M \<sigma> \<rho> P" by auto
  with K_infer[OF P' c] a one show ?thesis by simp
qed

lemma s_binder_sound:
  assumes r: "s_binder k \<Gamma> A t A' t' = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> A = sem M \<sigma> \<rho> A'"
    and "v \<in> elts (sem M \<sigma> \<rho> A) \<Longrightarrow> semb M \<sigma> \<rho> t v = semb M \<sigma> \<rho> t' v"
proof -
  define x where "x = tfresh \<Gamma> (max (tMaxFV A) (max (bMaxFV t) (bMaxFV t')))"
  from r have A: "k (RDefeq \<Gamma> A A') = yes"
    and b: "k (RDefeq (cext x A \<Gamma>) (bopen t (tFVar x)) (bopen t' (tFVar x))) = yes"
    unfolding s_binder_def x_def by (auto dest!: andB_yes simp: Let_def)
  from K_defeq[OF A c] show "sem M \<sigma> \<rho> A = sem M \<sigma> \<rho> A'" .
  have tx: "bMaxFV t < x" "bMaxFV t' < x"
    using tfresh_gt[of "max (tMaxFV A) (max (bMaxFV t) (bMaxFV t'))" \<Gamma>] unfolding x_def by simp_all
  assume v: "v \<in> elts (sem M \<sigma> \<rho> A)"
  have "ctxs M \<sigma> (\<rho>(x := v)) (cext x A \<Gamma>)"
    using c x_def _ v by (rule ctxs_extend) simp
  from K_defeq[OF b this] show "semb M \<sigma> \<rho> t v = semb M \<sigma> \<rho> t' v"
    by (simp add: semb_fresh[OF tx(1)] semb_fresh[OF tx(2)])
qed

lemma s_eta_sound:
  assumes r: "s_eta k \<Gamma> e lam = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> e = sem M \<sigma> \<rho> lam"
proof -
  from r obtain F P A B where F: "k (RInfer \<Gamma> e) = Some (PTm F)"
    and P: "s_as_pi k \<Gamma> F = Some (PTm P)" and PV: "tview P = VPi A B"
    and d: "k (RDefeq \<Gamma> (tLam A (bclose (tfresh \<Gamma> (max (tMaxFV A) (tMaxFV e)))
              (tApp e (tFVar (tfresh \<Gamma> (max (tMaxFV A) (tMaxFV e))))))) lam) = yes"
    unfolding s_eta_def by (auto elim!: bindT_E split: view.splits simp: Let_def)
  define x where "x = tfresh \<Gamma> (max (tMaxFV A) (tMaxFV e))"
  have ex: "tMaxFV e < x"
    using tfresh_gt[of "max (tMaxFV A) (tMaxFV e)" \<Gamma>] unfolding x_def by simp
  from K_infer[OF F c] s_as_pi_sound[OF P c] tview_eqs(6)[OF PV]
  have mem: "sem M \<sigma> \<rho> e \<in> elts (aPi (sem M \<sigma> \<rho> A) (semb M \<sigma> \<rho> B))" by simp
  have "semb M \<sigma> \<rho> (bclose x (tApp e (tFVar x))) = aapp (sem M \<sigma> \<rho> e)"
    by (rule HOL.ext) (simp add: sem_fresh[OF ex])
  then have "sem M \<sigma> \<rho> (tLam A (bclose x (tApp e (tFVar x)))) = sem M \<sigma> \<rho> e"
    using alam_aapp[OF mem] by simp
  with K_defeq[OF d c] show ?thesis by (simp add: x_def)
qed

lemma s_lit_sound:
  assumes r: "s_lit k \<Gamma> l other = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "m_lit M l = sem M \<sigma> \<rho> other"
proof -
  from r obtain n where l: "l = literal.Nat n"
    and d: "k (RDefeq \<Gamma> (tLitUnfold l) other) = yes"
    unfolding s_lit_def by (auto split: literal.splits view.splits)
  from K_defeq[OF d c] l show ?thesis by (simp add: lit_unfold_ok)
qed

lemma s_shape_sound:
  assumes r: "s_shape k \<Gamma> a b = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof (cases "tview a")
  case (VSort u)
  with r obtain v where b: "tview b = VSort v" and "equivL_dec u v"
    unfolding s_shape_def by (auto split: view.splits)
  from equivL_dec_sound[OF this(2)] tview_eqs(2)[OF VSort] tview_eqs(2)[OF b]
  show ?thesis by (simp add: equivL_def)
next
  case (VConst cn us)
  with r obtain vs where b: "tview b = VConst cn vs" and "list_all2 equivL_dec us vs"
    unfolding s_shape_def by (auto split: view.splits)
  from levels_eq[OF this(2)] tview_eqs(3)[OF VConst] tview_eqs(3)[OF b]
  show ?thesis by simp
next
  case (VPi A t)
  with r obtain A' t' where b: "tview b = VPi A' t'" and bi: "s_binder k \<Gamma> A t A' t' = yes"
    unfolding s_shape_def by (auto split: view.splits)
  from s_binder_sound[OF bi c] have "aPi (sem M \<sigma> \<rho> A) (semb M \<sigma> \<rho> t) = aPi (sem M \<sigma> \<rho> A') (semb M \<sigma> \<rho> t')"
    by (metis aPi_cong)
  with tview_eqs(6)[OF VPi] tview_eqs(6)[OF b] show ?thesis by simp
next
  case (VProj S i s)
  with r obtain s' where b: "tview b = VProj S i s'" and d: "k (RDefeq \<Gamma> s s') = yes"
    unfolding s_shape_def by (auto split: view.splits if_splits)
  from K_defeq[OF d c] tview_eqs(9)[OF VProj] tview_eqs(9)[OF b] show ?thesis by simp
next
  case (VApp f x)
  obtain h as where sa: "tspine a = (h, as)" by (cases "tspine a")
  obtain h' bs where sb: "tspine b = (h', bs)" by (cases "tspine b")
  from r VApp sa sb have l: "length as = length bs"
    and d: "k (RDefeq \<Gamma> h h') = yes" and e: "s_eqs k \<Gamma> (zip as bs) = yes"
    unfolding s_shape_def by (auto split: if_splits dest!: andB_yes)
  have "map (sem M \<sigma> \<rho>) as = map (sem M \<sigma> \<rho>) bs"
    using l s_eqs_sound[OF e c] by (induction as bs rule: list_induct2) auto
  with K_defeq[OF d c] tspine_eq[OF sa] tspine_eq[OF sb] show ?thesis
    by (simp add: sem_tApps)
qed (use r in \<open>auto simp: s_shape_def\<close>)

lemma s_lam_lam:
  assumes a: "tview a = VLam A t" and b: "tview b = VLam A' t'"
    and r: "s_binder k \<Gamma> A t A' t' = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof -
  from s_binder_sound[OF r c]
  have "alam (sem M \<sigma> \<rho> A) (semb M \<sigma> \<rho> t) = alam (sem M \<sigma> \<rho> A') (semb M \<sigma> \<rho> t')"
    by (metis alam_cong)
  with tview_eqs(5)[OF a] tview_eqs(5)[OF b] show ?thesis by simp
qed

lemma s_structural_sound:
  assumes r: "s_structural k \<Gamma> a b = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof (cases "\<exists>A t. tview a = VLam A t")
  case True
  then obtain A t where a: "tview a = VLam A t" by blast
  show ?thesis
  proof (cases "\<exists>A' t'. tview b = VLam A' t'")
    case True
    then obtain A' t' where b: "tview b = VLam A' t'" by blast
    with r a have "s_binder k \<Gamma> A t A' t' = yes" by (simp add: s_structural_def)
    from s_lam_lam[OF a b this c] show ?thesis .
  next
    case False
    with r a have "s_eta k \<Gamma> b a = yes"
      by (cases "tview b") (auto simp: s_structural_def)
    from s_eta_sound[OF this c] show ?thesis by simp
  qed
next
  case False
  note na = this
  show ?thesis
  proof (cases "\<exists>A' t'. tview b = VLam A' t'")
    case True
    then obtain A' t' where b: "tview b = VLam A' t'" by blast
    with r na have "s_eta k \<Gamma> a b = yes"
      by (cases "tview a") (auto simp: s_structural_def)
    from s_eta_sound[OF this c] show ?thesis .
  next
    case False
    note nb = this
    show ?thesis
    proof (cases "\<exists>l. tview a = VLit l")
      case True
      then obtain l where a: "tview a = VLit l" by blast
      with r nb have "s_lit k \<Gamma> l b = yes"
        by (cases "tview b") (auto simp: s_structural_def)
      from s_lit_sound[OF this c] tview_eqs(8)[OF a] show ?thesis by simp
    next
      case False
      note nla = this
      show ?thesis
      proof (cases "\<exists>l. tview b = VLit l")
        case True
        then obtain l where b: "tview b = VLit l" by blast
        with r na nla have "s_lit k \<Gamma> l a = yes"
          by (cases "tview a") (auto simp: s_structural_def)
        from s_lit_sound[OF this c] tview_eqs(8)[OF b] show ?thesis by simp
      next
        case False
        with r na nb nla have "s_shape k \<Gamma> a b = yes"
          by (cases "tview a"; cases "tview b") (auto simp: s_structural_def)
        from s_shape_sound[OF this c] show ?thesis .
      qed
    qed
  qed
qed

lemma s_struct_head_sound:
  assumes r: "s_struct_head C k \<Gamma> e = Some (PTm h)" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  obtains S us as ctor np nf ps cty where "tview h = VConst S us"
    "s_struct C S = Some (ctor, np, nf)" "s_const C ctor = Some (ps, cty)"
    "length us = length ps" "length as = np"
    "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))"
proof -
  from r obtain T0 T as S us ctor np nf ps cty where T0: "k (RInfer \<Gamma> e) = Some (PTm T0)"
    and T: "k (RWhnf True \<Gamma> T0) = Some (PTm T)" and sp: "tspine T = (h, as)"
    and h: "tview h = VConst S us" and st: "s_struct C S = Some (ctor, np, nf)"
    and ct: "s_const C ctor = Some (ps, cty)" and len: "length us = length ps" "length as = np"
    by (auto simp: s_struct_head_def elim!: bindT_E
        split: prod.splits view.splits option.splits if_splits)
  from tspine_eq[OF sp] tview_eqs(3)[OF h] have "T = tApps (tConst S us) as" by simp
  with K_infer[OF T0 c] K_whnf[OF T c]
  have "sem M \<sigma> \<rho> e \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))" by simp
  with h st ct len show ?thesis by (rule that)
qed

lemma s_projs_sound:
  "s_projs k \<Gamma> S a b n = yes \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> i < n \<Longrightarrow>
   m_proj M S i (sem M \<sigma> \<rho> a) = m_proj M S i (sem M \<sigma> \<rho> b)"
proof (induction n)
  case (Suc n)
  from andB_yes[OF Suc.prems(1)[unfolded s_projs.simps]]
  have 1: "k (RDefeq \<Gamma> (tProj S n a) (tProj S n b)) = yes" and 2: "s_projs k \<Gamma> S a b n = yes"
    by simp_all
  show ?case
  proof (cases "i = n")
    case True
    with K_defeq[OF 1 Suc.prems(2)] show ?thesis by simp
  next
    case False
    with Suc.prems(3) have "i < n" by simp
    from Suc.IH[OF 2 Suc.prems(2) this] show ?thesis .
  qed
qed simp

lemma s_struct_eta_sound:
  assumes r: "s_struct_eta C k \<Gamma> a b = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof -
  from r obtain h where ha: "s_struct_head C k \<Gamma> a = Some (PTm h)"
    and r1: "(case tview h of
        VConst S us \<Rightarrow> (case s_struct C S of
            Some (ctor, np, nf) \<Rightarrow>
              if nf = 0 \<or> is_app_of ctor (np + nf) a \<or> is_app_of ctor (np + nf) b then
                bindT (s_struct_head C k \<Gamma> b) (\<lambda>h'. case tview h' of
                   VConst S' us' \<Rightarrow> if S' = S then s_projs k \<Gamma> S a b nf else no
                 | _ \<Rightarrow> no)
              else no
          | None \<Rightarrow> no)
      | _ \<Rightarrow> no) = yes"
    unfolding s_struct_eta_def by (elim bindT_E) simp_all
  from s_struct_head_sound[OF ha c] obtain S us as ctor np nf ps cty where
    h: "tview h = VConst S us" and st: "s_struct C S = Some (ctor, np, nf)"
    and ct: "s_const C ctor = Some (ps, cty)" and len: "length us = length ps" "length as = np"
    and ma: "sem M \<sigma> \<rho> a \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))"
    by metis
  from r1 h st have r2: "bindT (s_struct_head C k \<Gamma> b) (\<lambda>h'. case tview h' of
       VConst S' us' \<Rightarrow> if S' = S then s_projs k \<Gamma> S a b nf else no | _ \<Rightarrow> no) = yes"
    by (simp split: if_splits)
  then obtain h' where hb: "s_struct_head C k \<Gamma> b = Some (PTm h')"
    and r3: "(case tview h' of
       VConst S' us' \<Rightarrow> if S' = S then s_projs k \<Gamma> S a b nf else no | _ \<Rightarrow> no) = yes"
    by (elim bindT_E) simp_all
  from s_struct_head_sound[OF hb c] obtain S' us' as' ctor' np' nf' ps' cty' where
    h': "tview h' = VConst S' us'" and st': "s_struct C S' = Some (ctor', np', nf')"
    and ct': "s_const C ctor' = Some (ps', cty')"
    and len': "length us' = length ps'" "length as' = np'"
    and mb: "sem M \<sigma> \<rho> b \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S' us') as'))"
    by metis
  from r3 h' have S: "S' = S" and pr: "s_projs k \<Gamma> S a b nf = yes"
    by (simp_all split: if_splits)
  from S st st' ct ct' have eq: "ctor' = ctor" "np' = np" "nf' = nf" "ps' = ps" by simp_all
  show ?thesis
    using st ct len len'[unfolded eq] ma mb[unfolded S]
    by (rule struct_eta_ok) (rule s_projs_sound[OF pr c])
qed

lemma s_lazy_sound:
  assumes r: "s_lazy C k \<Gamma> a b = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof (cases "a = b")
  case False
  with r consider
      (str) "s_structural k \<Gamma> a b = yes"
    | (eta) "s_struct_eta C k \<Gamma> a b = yes"
    | (shape) "s_shape k \<Gamma> a b = yes"
    | (right) b' where "tunfold C b = Some b'" "k (RDefeq \<Gamma> a b') = yes"
    | (left) a' where "tunfold C a = Some a'" "k (RDefeq \<Gamma> a' b) = yes"
    | (both) a' b' where "tunfold C a = Some a'" "tunfold C b = Some b'"
        "k (RDefeq \<Gamma> a' b') = yes"
    unfolding s_lazy_def
    by (auto split: option.splits if_splits dest!: orB_yes)
  then show ?thesis
  proof cases
    case str
    from s_structural_sound[OF this c] show ?thesis .
  next
    case eta
    from s_struct_eta_sound[OF this c] show ?thesis .
  next
    case shape
    from s_shape_sound[OF this c] show ?thesis .
  next
    case right
    from tunfold_sound[OF right(1)] K_defeq[OF right(2) c] show ?thesis by simp
  next
    case left
    from tunfold_sound[OF left(1)] K_defeq[OF left(2) c] show ?thesis by simp
  next
    case both
    from tunfold_sound[OF both(1)] tunfold_sound[OF both(2)] K_defeq[OF both(3) c]
    show ?thesis by simp
  qed
qed simp

lemma s_defeq_sound:
  assumes r: "s_defeq C k \<Gamma> a b = yes" and c: "ctxs M \<sigma> \<rho> \<Gamma>"
  shows "sem M \<sigma> \<rho> a = sem M \<sigma> \<rho> b"
proof (cases "a = b")
  case False
  with r consider
      (irrel) "s_irrel k \<Gamma> a b = yes"
    | (lazy) a1 b1 where "k (RWhnf False \<Gamma> a) = Some (PTm a1)"
        "k (RWhnf False \<Gamma> b) = Some (PTm b1)" "s_lazy C k \<Gamma> a1 b1 = yes"
    unfolding s_defeq_def by (auto dest!: orB_yes elim!: bindT_E)
  then show ?thesis
  proof cases
    case irrel
    from s_irrel_sound[OF this c] show ?thesis .
  next
    case lazy
    from K_whnf[OF lazy(1) c] K_whnf[OF lazy(2) c] s_lazy_sound[OF lazy(3) c]
    show ?thesis by simp
  qed
qed simp

subsection \<open>The step\<close>

text \<open>An answer in a part of the context holds in the whole context.\<close>
lemma sound_ans_with:
  assumes "sound_ans M (req_with \<Gamma>' r) y"
    and "\<And>\<sigma> \<rho>. ctxs M \<sigma> \<rho> (req_ctx r) \<Longrightarrow> ctxs M \<sigma> \<rho> \<Gamma>'"
  shows "sound_ans M r y"
  using assms by (cases r; cases y) auto

lemma s_dispatch_sound: "s_dispatch C k r = Some y \<Longrightarrow> sound_ans M r y"
proof (cases r)
  case (RInfer \<Gamma> e)
  assume "s_dispatch C k r = Some y"
  with RInfer show ?thesis
    by (cases y) (auto simp: s_dispatch_def intro: s_infer_sound)
next
  case (RSort \<Gamma> T)
  assume "s_dispatch C k r = Some y"
  with RSort show ?thesis
    by (cases y) (auto simp: s_dispatch_def intro: s_sort_sound)
next
  case (RDefeq \<Gamma> a b)
  assume "s_dispatch C k r = Some y"
  with RDefeq show ?thesis
    by (cases y) (auto simp: s_dispatch_def intro: s_defeq_sound)
next
  case (RWhnf d \<Gamma> e)
  assume "s_dispatch C k r = Some y"
  with RWhnf show ?thesis
    by (cases y) (auto simp: s_dispatch_def intro: s_whnf_sound)
next
  case (RNat \<Gamma> e)
  assume "s_dispatch C k r = Some y"
  with RNat show ?thesis
    by (cases y) (auto simp: s_dispatch_def intro: s_nat_sound)
qed

lemma s_step_sound: "s_step C k r = Some y \<Longrightarrow> sound_ans M r y"
proof -
  assume st: "s_step C k r = Some y"
  let ?\<Gamma>' = "restrict (req_ctx r) (req_fvs r)"
  show ?thesis
  proof (cases "shrinks ?\<Gamma>' (req_ctx r)")
    case True
    with st have "k (req_with ?\<Gamma>' r) = Some y" by (simp add: s_step_def Let_def)
    from sound_ans_with[OF K[OF this] ctxs_restrict] show ?thesis .
  next
    case False
    with st have "s_dispatch C k r = Some y" by (simp add: s_step_def Let_def)
    then show ?thesis by (rule s_dispatch_sound)
  qed
qed

end

section \<open>Soundness of the checker\<close>

theorem schk_sound:
  assumes "schk C r = Some y"
  shows "sound_ans M r y"
  by (rule schk.raw_induct[where P = "sound_ans M", OF _ assms]) (rule s_step_sound)

text \<open>A type that checks is an element of a sort; a value that checks is an element of its type.\<close>

theorem s_type_ok_sound:
  assumes "s_type_ok C ty"
  shows "\<exists>u. sem M \<sigma> \<rho> ty \<in> elts (sortV (evalL \<sigma> u))"
proof -
  from assms obtain u where "schk C (RSort cnil ty) = Some (PLvl u)"
    by (auto simp: s_type_ok_def split: option.splits resp.splits)
  from schk_sound[OF this] show ?thesis by auto
qed

theorem s_value_ok_sound:
  assumes "s_value_ok C v ty"
  shows "sem M \<sigma> \<rho> v \<in> elts (sem M \<sigma> \<rho> ty)"
proof -
  from assms obtain T where T: "schk C (RInfer cnil v) = Some (PTm T)"
    and eq: "T = ty \<or> schk C (RDefeq cnil T ty) = yes"
    by (auto simp: s_value_ok_def split: option.splits resp.splits)
  from schk_sound[OF T] have "sem M \<sigma> \<rho> v \<in> elts (sem M \<sigma> \<rho> T)" by simp
  moreover from eq schk_sound[of "RDefeq cnil T ty" "PBool True"]
  have "sem M \<sigma> \<rho> T = sem M \<sigma> \<rho> ty" by auto
  ultimately show ?thesis by simp
qed

end

end

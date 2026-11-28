theory CIC_SChk_Sound
  imports CIC_SChk
begin

text \<open>
  Soundness of the checker of \<open>CIC_SChk.thy\<close> against the interpretation: an inferred type
  contains the term's value, and terms found equal have equal values. No typing judgment and no
  metatheory is involved.
\<close>

section \<open>Contexts\<close>

fun ctxs :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> tctx \<Rightarrow> bool" where
  "ctxs M \<sigma> \<rho> [] = True"
| "ctxs M \<sigma> \<rho> ((x, A) # \<Gamma>) = (ctxs M \<sigma> \<rho> \<Gamma> \<and> \<rho> x \<in> elts (sem M \<sigma> \<rho> A))"

lemma ctxs_lookup: "ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> map_of \<Gamma> x = Some A \<Longrightarrow> \<rho> x \<in> elts (sem M \<sigma> \<rho> A)"
  by (induction \<Gamma>) (auto split: if_splits)

lemma fold_max_ge: "n \<le> fold (\<lambda>(x, A) m. max m (max x (tMaxFV A))) \<Gamma> n"
proof (induction \<Gamma> arbitrary: n)
  case (Cons p \<Gamma>)
  obtain x A where p: "p = (x, A)" by (cases p)
  from Cons.IH[of "max n (max x (tMaxFV A))"] p show ?case by simp
qed simp

lemma fold_max_mem:
  "(y, B) \<in> list.set \<Gamma> \<Longrightarrow>
   y \<le> fold (\<lambda>(x, A) m. max m (max x (tMaxFV A))) \<Gamma> n \<and>
   tMaxFV B \<le> fold (\<lambda>(x, A) m. max m (max x (tMaxFV A))) \<Gamma> n"
proof (induction \<Gamma> arbitrary: n)
  case (Cons p \<Gamma>)
  obtain x A where p: "p = (x, A)" by (cases p)
  show ?case
  proof (cases "(y, B) = p")
    case True
    with p have "max n (max y (tMaxFV B)) \<le> fold (\<lambda>(x, A) m. max m (max x (tMaxFV A))) \<Gamma> (max n (max y (tMaxFV B)))"
      using fold_max_ge by blast
    with True p show ?thesis by auto
  next
    case False
    with Cons.prems have "(y, B) \<in> list.set \<Gamma>" by simp
    from Cons.IH[OF this] p show ?thesis by simp
  qed
qed simp

lemma tfresh_gt: "n < tfresh \<Gamma> n"
  unfolding tfresh_def using fold_max_ge[of n \<Gamma>] by simp

lemma tfresh_mem: "(y, B) \<in> list.set \<Gamma> \<Longrightarrow> y < tfresh \<Gamma> n \<and> tMaxFV B < tfresh \<Gamma> n"
  unfolding tfresh_def using fold_max_mem[of y B \<Gamma> n] by simp

text \<open>A variable above everything in the context can be given any value.\<close>
lemma ctxs_upd:
  "ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> (\<And>y B. (y, B) \<in> list.set \<Gamma> \<Longrightarrow> y < x \<and> tMaxFV B < x) \<Longrightarrow>
   ctxs M \<sigma> (\<rho>(x := v)) \<Gamma>"
proof (induction \<Gamma>)
  case (Cons p \<Gamma>)
  obtain y B where p: "p = (y, B)" by (cases p)
  from Cons.prems(2)[of y B] p have yB: "y < x" "tMaxFV B < x" by auto
  from Cons.prems p have "ctxs M \<sigma> (\<rho>(x := v)) \<Gamma>"
    by (intro Cons.IH) auto
  moreover have "(\<rho>(x := v)) y = \<rho> y" using yB by simp
  moreover have "sem M \<sigma> (\<rho>(x := v)) B = sem M \<sigma> \<rho> B" using yB by (simp add: sem_fresh)
  ultimately show ?case using Cons.prems(1) p by (simp del: fun_upd_apply)
qed simp

lemma ctxs_extend:
  assumes "ctxs M \<sigma> \<rho> \<Gamma>" and x: "x = tfresh \<Gamma> n" and A: "tMaxFV A \<le> n"
    and v: "v \<in> elts (sem M \<sigma> \<rho> A)"
  shows "ctxs M \<sigma> (\<rho>(x := v)) ((x, A) # \<Gamma>)"
proof -
  have "tMaxFV A < x" using A tfresh_gt[of n \<Gamma>] x by simp
  then have "sem M \<sigma> (\<rho>(x := v)) A = sem M \<sigma> \<rho> A" by (simp add: sem_fresh)
  moreover have "ctxs M \<sigma> (\<rho>(x := v)) \<Gamma>"
    using assms(1) by (rule ctxs_upd) (use x tfresh_mem in blast)
  moreover have "(\<rho>(x := v)) x = v" by simp
  ultimately show ?thesis using v by (simp del: fun_upd_apply)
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
  and nat_lit_ok: "m_lit M (literal.Nat n) \<in> elts (m_const M ''Nat'' [])"
  and lit_unfold_ok: "sem M \<sigma> \<rho> (tLitUnfold (literal.Nat n)) = m_lit M (literal.Nat n)"
  and rule_ok:
    "s_rule C (c, kc) = Some (ps, n, lhs, rhs, ni, nc) \<Longrightarrow>
     s_const C c = Some (cps, cty) \<Longrightarrow> s_const C kc = Some (kps, kty) \<Longrightarrow>
     length us = length cps \<Longrightarrow> length cus = length kps \<Longrightarrow>
     rule_inst ps us' vars lhs = Some (tApps (tConst c us) as) \<Longrightarrow>
     rule_inst ps us' vars rhs = Some r \<Longrightarrow>
     s_strict C c = Some m \<Longrightarrow> m < length as \<Longrightarrow>
     tspine (as ! m) = (hk, cargs) \<Longrightarrow> tview hk = VConst kc cus \<Longrightarrow>
     sem_spine M \<sigma> \<rho> (tInstL cps us cty) as \<Longrightarrow> sem_spine M \<sigma> \<rho> (tInstL kps cus kty) cargs \<Longrightarrow>
     sem M \<sigma> \<rho> (tApps (tConst c us) as) = sem M \<sigma> \<rho> r"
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
  from assms(1,2) have "map_of \<Gamma> x = Some \<tau>"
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
  from r obtain \<tau>0 where b: "k (RInfer ((x, A) # \<Gamma>) (bopen b (tFVar x))) = Some (PTm \<tau>0)"
    and \<tau>: "\<tau> = tPi A (bclose x \<tau>0)"
    by (auto simp: s_infer_def e Let_def x_def elim!: bindT_E)
  have bx: "bMaxFV b < x"
    using tfresh_gt[of "max (tMaxFV A) (bMaxFV b)" \<Gamma>] unfolding x_def by simp
  have "semb M \<sigma> \<rho> b v \<in> elts (sem M \<sigma> (\<rho>(x := v)) \<tau>0)" if v: "v \<in> elts (sem M \<sigma> \<rho> A)" for v
  proof -
    have "ctxs M \<sigma> (\<rho>(x := v)) ((x, A) # \<Gamma>)"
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
    and b: "k (RSort ((x, A) # \<Gamma>) (bopen b (tFVar x))) = Some (PLvl v)"
    and \<tau>: "\<tau> = tSort (level.IMax u v)"
    by (auto simp: s_infer_def e Let_def x_def elim!: bindL_E)
  have bx: "bMaxFV b < x"
    using tfresh_gt[of "max (tMaxFV A) (bMaxFV b)" \<Gamma>] unfolding x_def by simp
  have "semb M \<sigma> \<rho> b w \<in> elts (sortV (evalL \<sigma> v))" if w: "w \<in> elts (sem M \<sigma> \<rho> A)" for w
  proof -
    have "ctxs M \<sigma> (\<rho>(x := w)) ((x, A) # \<Gamma>)"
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
  from r obtain n where "l = literal.Nat n" "\<tau> = tConst ''Nat'' []"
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

end

end

end

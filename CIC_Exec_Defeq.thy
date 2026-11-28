theory CIC_Exec_Defeq
  imports CIC_Exec_Infer
begin

text \<open>Soundness of one step of the definitional equality test.\<close>

section \<open>Inversion\<close>

lemma lam_inv_aux:
  "E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> \<forall>A b. e = Lam A b \<longrightarrow> (\<exists>u. E;\<Gamma> \<turnstile> A : Sort u)"
  "E;\<Gamma> \<turnstile> e1 \<equiv> e2 : \<tau> \<Longrightarrow> True"
  by (induction rule: typed_defeq.inducts) auto

lemma lam_inv:
  assumes "E;\<Gamma> \<turnstile> Lam A b : \<tau>"
  obtains u where "E;\<Gamma> \<turnstile> A : Sort u"
  using lam_inv_aux(1)[OF assms] by blast

lemma forall_inv_aux:
  "E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> \<forall>A b. e = ForallE A b \<longrightarrow> (\<exists>u. E;\<Gamma> \<turnstile> A : Sort u)"
  "E;\<Gamma> \<turnstile> e1 \<equiv> e2 : \<tau> \<Longrightarrow> True"
  by (induction rule: typed_defeq.inducts) auto

lemma forall_inv:
  assumes "E;\<Gamma> \<turnstile> ForallE A b : \<tau>"
  obtains u where "E;\<Gamma> \<turnstile> A : Sort u"
  using forall_inv_aux(1)[OF assms] by blast

lemma const_inv_aux:
  "E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow>
     \<forall>c us. e = Const c us \<longrightarrow> (\<exists>ps ty. constants E c = Some (ps, ty) \<and> length us = length ps)"
  "E;\<Gamma> \<turnstile> e1 \<equiv> e2 : \<tau> \<Longrightarrow> True"
  by (induction rule: typed_defeq.inducts) auto

lemma const_inv:
  assumes "E;\<Gamma> \<turnstile> Const c us : \<tau>"
  obtains ps ty where "constants E c = Some (ps, ty)" "length us = length ps"
  using const_inv_aux(1)[OF assms] by blast

lemma mkApps_head_typed: "E;\<Gamma> \<turnstile> mkApps h as : \<tau> \<Longrightarrow> \<exists>T. E;\<Gamma> \<turnstile> h : T"
proof (induction as arbitrary: \<tau> rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc a as)
  from snoc.prems have "E;\<Gamma> \<turnstile> App (mkApps h as) a : \<tau>" by simp
  then obtain A B where "E;\<Gamma> \<turnstile> mkApps h as : ForallE A B" by (rule app_inv)
  then show ?case by (rule snoc.IH)
qed

lemma mkApps_args_typed:
  "E;\<Gamma> \<turnstile> mkApps h as : \<tau> \<Longrightarrow> a \<in> set as \<Longrightarrow> \<exists>T. E;\<Gamma> \<turnstile> a : T"
proof (induction as arbitrary: \<tau> rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc b as)
  from snoc.prems(1) have "E;\<Gamma> \<turnstile> App (mkApps h as) b : \<tau>" by simp
  then obtain A B where f: "E;\<Gamma> \<turnstile> mkApps h as : ForallE A B" and b: "E;\<Gamma> \<turnstile> b : A"
    by (rule app_inv)
  from snoc.prems(2) have "a = b \<or> a \<in> set as" by auto
  with b snoc.IH[OF f] show ?case by auto
qed

text \<open>Equal heads and pairwise equal arguments give equal applications.\<close>
lemma spine_cong:
  assumes wb: "well_behaved E"
  shows "length as = length bs \<Longrightarrow> E;\<Gamma> \<turnstile> mkApps h as : \<tau> \<Longrightarrow> E;\<Gamma> \<turnstile> mkApps h' bs : \<tau>' \<Longrightarrow>
    \<exists>X. E;\<Gamma> \<turnstile> h \<equiv> h' : X \<Longrightarrow> list_all2 (\<lambda>x y. \<exists>X. E;\<Gamma> \<turnstile> x \<equiv> y : X) as bs \<Longrightarrow>
    \<exists>X. E;\<Gamma> \<turnstile> mkApps h as \<equiv> mkApps h' bs : X"
proof (induction as arbitrary: bs \<tau> \<tau>' rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc a as)
  from snoc.prems(1) obtain b bs' where bs: "bs = bs' @ [b]"
    by (cases bs rule: rev_cases) auto
  with snoc.prems(1) have len: "length as = length bs'" by simp
  from snoc.prems(5) bs len have all: "list_all2 (\<lambda>x y. \<exists>X. E;\<Gamma> \<turnstile> x \<equiv> y : X) as bs'"
    and ab: "\<exists>X. E;\<Gamma> \<turnstile> a \<equiv> b : X"
    by (simp_all add: list_all2_append)
  from snoc.prems(2) have "E;\<Gamma> \<turnstile> App (mkApps h as) a : \<tau>" by simp
  then obtain A B where f: "E;\<Gamma> \<turnstile> mkApps h as : ForallE A B" and a: "E;\<Gamma> \<turnstile> a : A"
    by (rule app_inv)
  from snoc.prems(3) bs have "E;\<Gamma> \<turnstile> App (mkApps h' bs') b : \<tau>'" by simp
  then obtain A' B' where f': "E;\<Gamma> \<turnstile> mkApps h' bs' : ForallE A' B'" by (rule app_inv)
  from snoc.IH[OF len f f' snoc.prems(4) all]
  obtain X where "E;\<Gamma> \<turnstile> mkApps h as \<equiv> mkApps h' bs' : X" ..
  moreover from ab obtain Y where "E;\<Gamma> \<turnstile> a \<equiv> b : Y" ..
  ultimately have "E;\<Gamma> \<turnstile> App (mkApps h as) a \<equiv> App (mkApps h' bs') b : inst0 B a"
    by (rule D_app[OF wb f a])
  with bs show ?case by auto
qed

section \<open>The parts of the test\<close>

context
  fixes C :: cenv and W :: whnf_funs and K :: chk_funs
  assumes wb: "well_behaved (env_of C)"
    and W: "whnf_sound (env_of C) W"
    and K: "chk_sound (env_of C) K"
begin

lemma K_infer: "k_infer K \<Gamma> e = Some \<tau> \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> e : \<tau>"
  using K by (simp add: chk_sound_def)

lemma K_isort: "k_isort K \<Gamma> T = Some u \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> T : Sort u"
  using K by (simp add: chk_sound_def)

lemma K_defeq:
  "k_defeq K \<Gamma> a b \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow>
   env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
  using K unfolding chk_sound_def by blast

lemma head_eq_sound:
  assumes "head_eq h h'" and ty: "env_of C;\<Gamma> \<turnstile> h : \<tau>"
  shows "\<exists>X. env_of C;\<Gamma> \<turnstile> h \<equiv> h' : X"
proof (cases "h = h'")
  case True
  with ty show ?thesis by (auto intro: D_refl)
next
  case False
  with assms(1) obtain c us vs where h: "h = Const c us" "h' = Const c vs"
    and lv: "list_all2 equivL_dec us vs"
    by (auto simp: head_eq_def split: expr.splits)
  from ty h obtain ps ty' where "constants (env_of C) c = Some (ps, ty')" "length us = length ps"
    by (auto elim: const_inv)
  moreover from lv have "list_all2 (\<approx>\<^sub>L) us vs"
    by (rule list_all2_mono) (rule equivL_dec_sound)
  ultimately show ?thesis using h by (blast intro: D_const)
qed

lemma spine_eq_sound:
  assumes sp: "spine_eq K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  obtain h as h' bs where sa: "strip_app a = (h, as)" and sb: "strip_app b = (h', bs)"
    by (cases "strip_app a"; cases "strip_app b") auto
  then have a: "a = mkApps h as" and b: "b = mkApps h' bs"
    by (auto dest: strip_app_mkApps)
  from sp sa sb have len: "length as = length bs"
    and hd: "head_eq h h' \<or> k_defeq K \<Gamma> h h'"
    and args: "list_all2 (k_defeq K \<Gamma>) as bs"
    by (auto simp: spine_eq_def)
  from ta a obtain T where th: "env_of C;map_of \<Gamma> \<turnstile> h : T" by (auto dest: mkApps_head_typed)
  from tb b obtain T' where th': "env_of C;map_of \<Gamma> \<turnstile> h' : T'" by (auto dest: mkApps_head_typed)
  from hd th th' have heads: "\<exists>X. env_of C;map_of \<Gamma> \<turnstile> h \<equiv> h' : X"
    by (auto dest: head_eq_sound K_defeq)
  have "list_all2 (\<lambda>x y. \<exists>X. env_of C;map_of \<Gamma> \<turnstile> x \<equiv> y : X) as bs"
    unfolding list_all2_conv_all_nth
  proof (intro conjI allI impI)
    show "length as = length bs" by (rule len)
  next
    fix i assume i: "i < length as"
    then obtain X where "env_of C;map_of \<Gamma> \<turnstile> as ! i : X"
      using mkApps_args_typed[OF ta[unfolded a] nth_mem] by blast
    moreover from i len obtain Y where "env_of C;map_of \<Gamma> \<turnstile> bs ! i : Y"
      using mkApps_args_typed[OF tb[unfolded b] nth_mem] by fastforce
    moreover from args i have "k_defeq K \<Gamma> (as ! i) (bs ! i)"
      by (simp add: list_all2_conv_all_nth)
    ultimately show "\<exists>X. env_of C;map_of \<Gamma> \<turnstile> as ! i \<equiv> bs ! i : X"
      by (blast dest: K_defeq)
  qed
  from spine_cong[OF wb len ta[unfolded a] tb[unfolded b] heads this] ta
  show ?thesis unfolding a b by (blast intro: D_retype[OF wb])
qed

lemma binder_lam_sound:
  assumes be: "binder_eq False K \<Gamma> A t A' t'"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> Lam A t : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> Lam A' t' : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> Lam A t \<equiv> Lam A' t' : \<tau>a"
proof -
  define x where "x = fresh \<Gamma> [t, t']"
  from ta obtain u where A: "env_of C;map_of \<Gamma> \<turnstile> A : Sort u" by (rule lam_inv)
  from tb obtain u' where A': "env_of C;map_of \<Gamma> \<turnstile> A' : Sort u'" by (rule lam_inv)
  from be have dA: "k_defeq K \<Gamma> A A'"
    and bo: "k_infer K ((x, A) # \<Gamma>) (inst0 t (FVar x)) \<noteq> None"
    and bo': "k_infer K ((x, A) # \<Gamma>) (inst0 t' (FVar x)) \<noteq> None"
    and d: "k_defeq K ((x, A) # \<Gamma>) (inst0 t (FVar x)) (inst0 t' (FVar x))"
    by (simp_all add: binder_eq_def Let_def x_def)
  from bo obtain T where T: "env_of C;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 t (FVar x) : T"
    by (auto dest: K_infer)
  from bo' obtain T' where T': "env_of C;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 t' (FVar x) : T'"
    by (auto dest: K_infer)
  from K_defeq[OF d] T T'
  have deq: "env_of C;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 t (FVar x) \<equiv> inst0 t' (FVar x) : T" by simp
  have "env_of C;map_of \<Gamma> \<turnstile> Lam A t \<equiv> Lam A' t' : ForallE A (abs0 x T)"
    by (rule D_lam[OF wb A K_defeq[OF dA A A'] deq refl refl])
       (simp_all add: x_def fresh_ctx fresh_fvars)
  from D_retype[OF wb this ta] show ?thesis .
qed

lemma binder_pi_sound:
  assumes be: "binder_eq True K \<Gamma> A t A' t'"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> ForallE A t : \<tau>a"
    and tb: "env_of C;map_of \<Gamma> \<turnstile> ForallE A' t' : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> ForallE A t \<equiv> ForallE A' t' : \<tau>a"
proof -
  define x where "x = fresh \<Gamma> [t, t']"
  from ta obtain u where A: "env_of C;map_of \<Gamma> \<turnstile> A : Sort u" by (rule forall_inv)
  from tb obtain u' where A': "env_of C;map_of \<Gamma> \<turnstile> A' : Sort u'" by (rule forall_inv)
  from be have dA: "k_defeq K \<Gamma> A A'"
    and bo: "k_isort K ((x, A) # \<Gamma>) (inst0 t (FVar x)) \<noteq> None"
    and bo': "k_infer K ((x, A) # \<Gamma>) (inst0 t' (FVar x)) \<noteq> None"
    and d: "k_defeq K ((x, A) # \<Gamma>) (inst0 t (FVar x)) (inst0 t' (FVar x))"
    by (simp_all add: binder_eq_def Let_def x_def)
  from bo obtain v where T: "env_of C;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 t (FVar x) : Sort v"
    by (auto dest: K_isort)
  from bo' obtain T' where T': "env_of C;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 t' (FVar x) : T'"
    by (auto dest: K_infer)
  from K_defeq[OF d] T T'
  have deq: "env_of C;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 t (FVar x) \<equiv> inst0 t' (FVar x) : Sort v"
    by simp
  have "env_of C;map_of \<Gamma> \<turnstile> ForallE A t \<equiv> ForallE A' t' : Sort (level.IMax u v)"
    by (rule D_forall[OF wb A K_defeq[OF dA A A'] T deq refl refl])
       (simp_all add: x_def fresh_ctx fresh_fvars)
  from D_retype[OF wb this ta] show ?thesis .
qed

lemma eta_eq_sound:
  assumes eta: "eta_eq W K \<Gamma> e lam"
    and te: "env_of C;map_of \<Gamma> \<turnstile> e : \<tau>e" and tl: "env_of C;map_of \<Gamma> \<turnstile> lam : \<tau>l"
  shows "env_of C;map_of \<Gamma> \<turnstile> e \<equiv> lam : \<tau>e"
proof -
  from eta obtain F A B where F: "k_infer K \<Gamma> e = Some F"
    and pi: "ensure_pi W K \<Gamma> F = Some (A, B)"
    and d: "k_defeq K \<Gamma> (Lam A (App e (BVar 0))) lam"
    by (auto simp: eta_eq_def split: option.splits)
  from ensure_pi_sound[OF wb W K pi K_infer[OF F]]
  have e: "env_of C;map_of \<Gamma> \<turnstile> e : ForallE A B" .
  from D_eta[OF e]
  have ex: "env_of C;map_of \<Gamma> \<turnstile> Lam A (App e (BVar 0)) \<equiv> e : ForallE A B" .
  from K_defeq[OF d wb_lhs[OF wb ex] tl]
  have "env_of C;map_of \<Gamma> \<turnstile> Lam A (App e (BVar 0)) \<equiv> lam : ForallE A B" .
  from D_trans_any[OF wb D_symm[OF ex] this] te show ?thesis by (blast intro: D_retype[OF wb])
qed

lemma eta_eq_sound':
  "eta_eq W K \<Gamma> b a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow>
   env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
  by (blast intro: D_retype[OF wb] D_symm dest: eta_eq_sound)

lemma lit_eq_sound:
  assumes le: "lit_eq K \<Gamma> l other"
    and tl: "env_of C;map_of \<Gamma> \<turnstile> Lit l : \<tau>" and to: "env_of C;map_of \<Gamma> \<turnstile> other : \<tau>'"
  shows "env_of C;map_of \<Gamma> \<turnstile> Lit l \<equiv> other : \<tau>"
proof -
  from le have d: "k_defeq K \<Gamma> (lit_unfold l) other"
    by (auto simp: lit_eq_def split: expr.splits)
  from D_lit[OF tl refl] have ul: "env_of C;map_of \<Gamma> \<turnstile> Lit l \<equiv> lit_unfold l : \<tau>" .
  from K_defeq[OF d wb_rhs[OF wb ul] to] ul show ?thesis
    by (blast intro: typed_defeq.trans_eq)
qed

lemma lit_eq_sound':
  "lit_eq K \<Gamma> l a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> Lit l : \<tau>b \<Longrightarrow>
   env_of C;map_of \<Gamma> \<turnstile> a \<equiv> Lit l : \<tau>a"
  by (blast intro: D_retype[OF wb] D_symm dest: lit_eq_sound)

lemma same_shape_sound:
  assumes ss: "same_shape K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof (cases a)
  case (Sort u)
  with ss obtain v where b: "b = Sort v" and "equivL_dec u v"
    by (auto simp: same_shape_def split: expr.splits)
  then have "env_of C;map_of \<Gamma> \<turnstile> Sort u \<equiv> Sort v : Sort (level.Succ u)"
    by (intro D_sort equivL_dec_sound)
  with ta show ?thesis unfolding Sort b by (blast intro: D_retype[OF wb])
next
  case (Const c us)
  with ss have "head_eq a b" by (auto simp: same_shape_def split: expr.splits)
  from head_eq_sound[OF this ta] ta show ?thesis by (blast intro: D_retype[OF wb])
next
  case (ForallE A t)
  with ss obtain A' t' where b: "b = ForallE A' t'" and "binder_eq True K \<Gamma> A t A' t'"
    by (auto simp: same_shape_def split: expr.splits)
  with ta tb show ?thesis unfolding ForallE b by (blast intro: binder_pi_sound)
next
  case (Proj S i s)
  with ss obtain s' where b: "b = Proj S i s'" and d: "k_defeq K \<Gamma> s s'"
    by (auto simp: same_shape_def split: expr.splits)
  from ta Proj obtain T where s: "env_of C;map_of \<Gamma> \<turnstile> s : T" by (auto elim: proj_inv)
  from tb b obtain T' where s': "env_of C;map_of \<Gamma> \<turnstile> s' : T'" by (auto elim: proj_inv)
  from D_proj[OF ta[unfolded Proj] K_defeq[OF d s s']] show ?thesis unfolding Proj b .
next
  case (App f x)
  with ss have "spine_eq K \<Gamma> a b" by (auto simp: same_shape_def split: expr.splits)
  from spine_eq_sound[OF this ta tb] show ?thesis .
qed (use ss in \<open>simp_all add: same_shape_def\<close>)

lemma structural_sound:
  assumes st: "structural W K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  consider (lam) A t A' t' where "a = Lam A t" "b = Lam A' t'" "binder_eq False K \<Gamma> A t A' t'"
    | (eta1) "eta_eq W K \<Gamma> a b" | (eta2) "eta_eq W K \<Gamma> b a"
    | (lit1) l where "a = Lit l" "lit_eq K \<Gamma> l b" | (lit2) l where "b = Lit l" "lit_eq K \<Gamma> l a"
    | (shape) "same_shape K \<Gamma> a b"
    using st unfolding structural_def by (auto split: expr.splits)
  then show ?thesis
  proof cases
    case lam
    with ta tb show ?thesis by (blast intro: binder_lam_sound)
  next
    case eta1
    from eta_eq_sound[OF this ta tb] show ?thesis .
  next
    case eta2
    from eta_eq_sound'[OF this ta tb] show ?thesis .
  next
    case lit1
    with ta tb show ?thesis by (blast intro: lit_eq_sound)
  next
    case lit2
    with ta tb show ?thesis by (blast intro: lit_eq_sound')
  next
    case shape
    from same_shape_sound[OF this ta tb] show ?thesis .
  qed
qed

lemma proof_irrel_sound:
  assumes pi: "proof_irrel K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  from pi obtain P l P' where P: "k_infer K \<Gamma> a = Some P" and l: "k_isort K \<Gamma> P = Some l"
    and z: "equivL_dec l level.Zero" and P': "k_infer K \<Gamma> b = Some P'"
    and conv: "P' = P \<or> (k_isort K \<Gamma> P' \<noteq> None \<and> k_defeq K \<Gamma> P' P)"
    by (auto simp: proof_irrel_def split: option.splits)
  from T_sort_conv[OF K_isort[OF l] equivL_dec_sound[OF z]]
  have isP: "env_of C;map_of \<Gamma> \<turnstile> P : Sort level.Zero" .
  have "env_of C;map_of \<Gamma> \<turnstile> b : P"
  proof (cases "P' = P")
    case True
    with K_infer[OF P'] show ?thesis by simp
  next
    case False
    with conv obtain u' where s: "k_isort K \<Gamma> P' = Some u'" and d: "k_defeq K \<Gamma> P' P" by auto
    from T_conv_any[OF wb K_infer[OF P'] K_isort[OF s] K_defeq[OF d K_isort[OF s] isP]]
    show ?thesis .
  qed
  from D_irrel[OF isP K_infer[OF P] this] ta show ?thesis by (blast intro: D_retype[OF wb])
qed

lemma wrap_defeq:
  assumes "steps (env_of C) a a'" "steps (env_of C) b b'" "k_defeq K \<Gamma> a' b'"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
  using assms by (blast intro: D_wrap[OF wb] K_defeq T_steps[OF wb])

lemma lazy_delta_sound:
  assumes lz: "lazy_delta C W K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  consider (eq) "a = b"
    | (left) a' where "unfold_def C a = Some a'" "k_defeq K \<Gamma> a' b"
    | (right) b' where "unfold_def C b = Some b'" "k_defeq K \<Gamma> a b'"
    | (both) a' b' where "unfold_def C a = Some a'" "unfold_def C b = Some b'" "k_defeq K \<Gamma> a' b'"
    | (struct) "structural W K \<Gamma> a b"
    | (spine) "spine_eq K \<Gamma> a b"
    using lz unfolding lazy_delta_def Let_def by (auto split: option.splits if_splits)
  then show ?thesis
  proof cases
    case eq
    with ta show ?thesis by (auto intro: D_refl)
  next
    case left
    from wrap_defeq[OF unfold_def_sound[OF left(1)] S_refl left(2) ta tb] show ?thesis .
  next
    case right
    from wrap_defeq[OF S_refl unfold_def_sound[OF right(1)] right(2) ta tb] show ?thesis .
  next
    case both
    from wrap_defeq[OF unfold_def_sound[OF both(1)] unfold_def_sound[OF both(2)] both(3) ta tb]
    show ?thesis .
  next
    case struct
    from structural_sound[OF this ta tb] show ?thesis .
  next
    case spine
    from spine_eq_sound[OF this ta tb] show ?thesis .
  qed
qed

lemma defeq_step_sound_aux:
  assumes ds: "defeq_step C W K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof (cases "a = b")
  case True
  with ta show ?thesis by (auto intro: D_refl)
next
  case False
  show ?thesis
  proof (cases "proof_irrel K \<Gamma> a b")
    case True
    from proof_irrel_sound[OF this ta tb] show ?thesis .
  next
    case irrel: False
    with \<open>a \<noteq> b\<close> ds obtain a1 b1 where a1: "w_core W a = Some a1" and b1: "w_core W b = Some b1"
      and lz: "lazy_delta C W K \<Gamma> a1 b1"
      by (auto simp: defeq_step_def split: option.splits)
    from W a1 b1 have sa: "steps (env_of C) a a1" and sb: "steps (env_of C) b b1"
      by (auto simp: whnf_sound_def)
    from lazy_delta_sound[OF lz T_steps[OF wb ta sa] T_steps[OF wb tb sb]]
    have "env_of C;map_of \<Gamma> \<turnstile> a1 \<equiv> b1 : \<tau>a" .
    from D_wrap[OF wb ta tb sa sb this] show ?thesis .
  qed
qed

end

lemma defeq_step_sound:
  "well_behaved (env_of C) \<Longrightarrow> whnf_sound (env_of C) W \<Longrightarrow> chk_sound (env_of C) K \<Longrightarrow>
   defeq_step C W K \<Gamma> a b \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow>
   env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
  by (rule defeq_step_sound_aux)

end

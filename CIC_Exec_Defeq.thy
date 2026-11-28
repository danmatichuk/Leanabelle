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

lemma K_whnf:
  "k_whnf K \<Gamma> e = Some e' \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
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
  assumes eta: "eta_eq K \<Gamma> e lam"
    and te: "env_of C;map_of \<Gamma> \<turnstile> e : \<tau>e" and tl: "env_of C;map_of \<Gamma> \<turnstile> lam : \<tau>l"
  shows "env_of C;map_of \<Gamma> \<turnstile> e \<equiv> lam : \<tau>e"
proof -
  from eta obtain F A B where F: "k_infer K \<Gamma> e = Some F"
    and pi: "ensure_pi K \<Gamma> F = Some (A, B)"
    and d: "k_defeq K \<Gamma> (Lam A (App e (BVar 0))) lam"
    by (auto simp: eta_eq_def split: option.splits)
  from ensure_pi_sound[OF wb K pi K_infer[OF F]]
  have e: "env_of C;map_of \<Gamma> \<turnstile> e : ForallE A B" .
  from D_eta[OF e]
  have ex: "env_of C;map_of \<Gamma> \<turnstile> Lam A (App e (BVar 0)) \<equiv> e : ForallE A B" .
  from K_defeq[OF d wb_lhs[OF wb ex] tl]
  have "env_of C;map_of \<Gamma> \<turnstile> Lam A (App e (BVar 0)) \<equiv> lam : ForallE A B" .
  from D_trans_any[OF wb D_symm[OF ex] this] te show ?thesis by (blast intro: D_retype[OF wb])
qed

lemma eta_eq_sound':
  "eta_eq K \<Gamma> b a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow>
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

lemma major_K_sound:
  assumes mk: "major_K C K \<Gamma> r mj = Some new" and tm: "env_of C;map_of \<Gamma> \<turnstile> mj : \<tau>"
  shows "env_of C;map_of \<Gamma> \<turnstile> mj \<equiv> new : \<tau>"
proof -
  from mk obtain T l T' where T: "k_infer K \<Gamma> mj = Some T" and l: "k_isort K \<Gamma> T = Some l"
    and T': "k_whnf K \<Gamma> T = Some T'" and z: "equivL_dec l level.Zero"
    and ck: "check_expr K \<Gamma> new T'"
    by (auto simp: major_K_def Let_def split: option.splits prod.splits expr.splits if_splits)
  from K_whnf[OF T' K_isort[OF l]]
  have eq: "env_of C;map_of \<Gamma> \<turnstile> T \<equiv> T' : Sort l" .
  from T_conv[OF K_infer[OF T] eq] have m: "env_of C;map_of \<Gamma> \<turnstile> mj : T'" .
  from T_sort_conv[OF wb_rhs[OF wb eq] equivL_dec_sound[OF z]]
  have P: "env_of C;map_of \<Gamma> \<turnstile> T' : Sort level.Zero" .
  from check_expr_sound[OF wb K ck] have n: "env_of C;map_of \<Gamma> \<turnstile> new : T'" .
  from D_retype[OF wb D_irrel[OF P m n] tm] show ?thesis .
qed

lemma unstick_step_app:
  "\<not> (\<exists>S i s. e = Proj S i s) \<Longrightarrow> unstick_step C K \<Gamma> e = (case strip_app e of
        (Const r us, as) \<Rightarrow> (case c_strict C r of
            Some m \<Rightarrow>
              if m < length as then
                (case c_krec C r of
                  Some kr \<Rightarrow> (case major_K C K \<Gamma> r (as ! m) of
                      Some new \<Rightarrow> Some (Some (mkApps (Const r us) (as[m := new])))
                    | None \<Rightarrow> None)
                | None \<Rightarrow> (case k_whnf K \<Gamma> (as ! m) of
                    None \<Rightarrow> None
                  | Some mj \<Rightarrow>
                      Some (if mj \<noteq> as ! m then Some (mkApps (Const r us) (as[m := mj]))
                            else None)))
              else Some None
          | None \<Rightarrow> Some None)
      | _ \<Rightarrow> Some None)"
  by (cases e) (simp_all add: unstick_step_def)

lemma unstick_step_sound:
  assumes us: "unstick_step C K \<Gamma> e = Some (Some e')" and te: "env_of C;map_of \<Gamma> \<turnstile> e : \<tau>"
  shows "env_of C;map_of \<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
proof (cases "\<exists>S i s. e = Proj S i s")
  case True
  then obtain S i s where e: "e = Proj S i s" by blast
  with us obtain s' where w: "k_whnf K \<Gamma> s = Some s'" and e': "e' = Proj S i s'"
    by (auto simp: unstick_step_def split: option.splits if_splits)
  from te e obtain T where s: "env_of C;map_of \<Gamma> \<turnstile> s : T" by (auto elim: proj_inv)
  from D_proj[OF te[unfolded e] K_whnf[OF w s]] show ?thesis unfolding e e' .
next
  case False
  from us[unfolded unstick_step_app[OF False]]
  obtain r us' as m where sa: "strip_app e = (Const r us', as)" and m: "m < length as"
    and rep: "(\<exists>new. major_K C K \<Gamma> r (as ! m) = Some new \<and> e' = mkApps (Const r us') (as[m := new])) \<or>
              (\<exists>mj. k_whnf K \<Gamma> (as ! m) = Some mj \<and> e' = mkApps (Const r us') (as[m := mj]))"
    by (auto split: prod.splits expr.splits option.splits if_splits)
  from sa have e: "e = mkApps (Const r us') as" by (rule strip_app_mkApps)
  note te' = te[unfolded e]
  from rep show ?thesis
  proof (elim disjE exE conjE)
    fix new assume mk: "major_K C K \<Gamma> r (as ! m) = Some new"
      and e': "e' = mkApps (Const r us') (as[m := new])"
    show ?thesis unfolding e e'
      by (rule mkApps_arg_eq[OF _ m refl te']) (rule major_K_sound[OF mk], assumption)
  next
    fix mj assume w: "k_whnf K \<Gamma> (as ! m) = Some mj"
      and e': "e' = mkApps (Const r us') (as[m := mj])"
    show ?thesis unfolding e e'
      by (rule mkApps_arg_eq[OF _ m refl te']) (rule K_whnf[OF w], assumption)
  qed
qed

lemma whnf_step_sound_aux:
  assumes ws: "whnf_step C W K \<Gamma> e = Some e'" and te: "env_of C;map_of \<Gamma> \<turnstile> e : \<tau>"
  shows "env_of C;map_of \<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
proof -
  from ws obtain e1 where w: "w_full W e = Some e1"
    and rest: "(unstick_step C K \<Gamma> e1 = Some None \<and> e' = e1) \<or>
               (\<exists>e2. unstick_step C K \<Gamma> e1 = Some (Some e2) \<and> k_whnf K \<Gamma> e2 = Some e')"
    by (auto simp: whnf_step_def split: option.splits)
  from W w have st: "steps (env_of C) e e1" by (auto simp: whnf_sound_def)
  note d1 = D_steps[OF wb te st] and t1 = T_steps[OF wb te st]
  from rest show ?thesis
  proof (elim disjE exE conjE)
    assume "unstick_step C K \<Gamma> e1 = Some None" "e' = e1"
    with d1 show ?thesis by simp
  next
    fix e2 assume u: "unstick_step C K \<Gamma> e1 = Some (Some e2)" and k: "k_whnf K \<Gamma> e2 = Some e'"
    note d2 = unstick_step_sound[OF u t1]
    note d3 = K_whnf[OF k wb_rhs[OF wb d2]]
    from d1 d2 d3 show ?thesis by (blast intro: typed_defeq.trans_eq)
  qed
qed

lemma eta_struct_sound:
  assumes es: "eta_struct C K \<Gamma> t s"
    and tt: "env_of C;map_of \<Gamma> \<turnstile> t : \<tau>t" and ts: "env_of C;map_of \<Gamma> \<turnstile> s : \<tau>s"
  shows "env_of C;map_of \<Gamma> \<turnstile> t \<equiv> s : \<tau>t"
proof -
  from es obtain T' where T': "k_infer K \<Gamma> t = Some T'"
    by (cases "k_infer K \<Gamma> t") (auto simp: eta_struct_def)
  from es T' obtain l where l: "k_isort K \<Gamma> T' = Some l"
    by (cases "k_isort K \<Gamma> T'") (auto simp: eta_struct_def)
  from es T' l obtain T where w: "k_whnf K \<Gamma> T' = Some T"
    by (cases "k_whnf K \<Gamma> T'") (auto simp: eta_struct_def)
  obtain h as where sa0: "strip_app T = (h, as)" by (cases "strip_app T")
  from es T' l w sa0 obtain S us where h: "h = Const S us"
    by (cases h) (auto simp: eta_struct_def)
  note sa = sa0[unfolded h]
  from es T' l w sa obtain ctor np nf where st: "c_struct C S = Some (ctor, np, nf)"
    by (cases "c_struct C S") (auto simp: eta_struct_def)
  from es T' l w sa st have len: "length as = np"
    and ck: "check_expr K \<Gamma> (mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf])) T"
    and rest0: "if nf = 0 then check_expr K \<Gamma> s T
       else (case fst (strip_app s) of
           Const k vs \<Rightarrow> k = ctor \<and> 
             spine_eq K \<Gamma> (mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf])) s
         | _ \<Rightarrow> False)"
    by (simp_all add: eta_struct_def Let_def del: foldl_append)
  from rest0 have rest: "(nf = 0 \<and> check_expr K \<Gamma> s T) \<or>
       (nf \<noteq> 0 \<and> spine_eq K \<Gamma> (mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf])) s)"
    by (auto split: if_splits expr.splits)
  let ?ex = "mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf])"
  let ?T = "mkApps (Const S us) as"
  from sa have T: "T = ?T" by (rule strip_app_mkApps)
  note eqT = K_whnf[OF w K_isort[OF l]]
  from T_conv[OF K_infer[OF T'] eqT] have tT: "env_of C;map_of \<Gamma> \<turnstile> t : ?T" unfolding T .
  from check_expr_sound[OF wb K ck] have ex: "env_of C;map_of \<Gamma> \<turnstile> ?ex : ?T" unfolding T .
  from st have st': "structs (env_of C) S = Some (ctor, np, nf)" by simp
  from typed_defeq.struct_eta[OF st' len tT ex]
  have d1: "env_of C;map_of \<Gamma> \<turnstile> t \<equiv> ?ex : ?T" .
  from rest have "\<exists>X. env_of C;map_of \<Gamma> \<turnstile> ?ex \<equiv> s : X"
  proof (elim disjE conjE)
    assume nf0: "nf = 0" and cs: "check_expr K \<Gamma> s T"
    from check_expr_sound[OF wb K cs] have sT: "env_of C;map_of \<Gamma> \<turnstile> s : ?T" unfolding T .
    from ex nf0 have ex0: "env_of C;map_of \<Gamma> \<turnstile>
        mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i s) [0..<nf]) : ?T"
      by simp
    from typed_defeq.struct_eta[OF st' len sT ex0] nf0
    have "env_of C;map_of \<Gamma> \<turnstile> s \<equiv> ?ex : ?T" by simp
    then show ?thesis by (blast intro: D_symm)
  next
    assume "nf \<noteq> 0" and d: "spine_eq K \<Gamma> ?ex s"
    from spine_eq_sound[OF d ex ts] show ?thesis by blast
  qed
  then obtain X where d2: "env_of C;map_of \<Gamma> \<turnstile> ?ex \<equiv> s : X" ..
  from D_retype[OF wb D_trans_any[OF wb d1 d2] tt] show ?thesis .
qed

lemma eta_struct_sound':
  "eta_struct C K \<Gamma> b a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow>
   env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
  by (blast intro: D_retype[OF wb] D_symm dest: eta_struct_sound)

lemma structural_sound:
  assumes st: "structural C K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  consider (lam) A t A' t' where "a = Lam A t" "b = Lam A' t'" "binder_eq False K \<Gamma> A t A' t'"
    | (eta1) "eta_eq K \<Gamma> a b" | (eta2) "eta_eq K \<Gamma> b a"
    | (lit1) l where "a = Lit l" "lit_eq K \<Gamma> l b" | (lit2) l where "b = Lit l" "lit_eq K \<Gamma> l a"
    | (shape) "same_shape K \<Gamma> a b"
    | (es1) "eta_struct C K \<Gamma> a b" | (es2) "eta_struct C K \<Gamma> b a"
    using st unfolding structural_def by (cases a; cases b) auto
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
  next
    case es1
    from eta_struct_sound[OF this ta tb] show ?thesis .
  next
    case es2
    from eta_struct_sound'[OF this ta tb] show ?thesis .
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
  assumes lz: "lazy_delta C K \<Gamma> a b"
    and ta: "env_of C;map_of \<Gamma> \<turnstile> a : \<tau>a" and tb: "env_of C;map_of \<Gamma> \<turnstile> b : \<tau>b"
  shows "env_of C;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
proof -
  consider (eq) "a = b"
    | (left) a' where "unfold_def C a = Some a'" "k_defeq K \<Gamma> a' b"
    | (right) b' where "unfold_def C b = Some b'" "k_defeq K \<Gamma> a b'"
    | (both) a' b' where "unfold_def C a = Some a'" "unfold_def C b = Some b'" "k_defeq K \<Gamma> a' b'"
    | (struct) "structural C K \<Gamma> a b"
    | (spine) "spine_eq K \<Gamma> a b"
    | (ua) a' where "unstick_step C K \<Gamma> a = Some (Some a')" "k_defeq K \<Gamma> a' b"
    | (ub) b' where "unstick_step C K \<Gamma> b = Some (Some b')" "k_defeq K \<Gamma> a b'"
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
  next
    case ua
    note d1 = unstick_step_sound[OF ua(1) ta]
    from K_defeq[OF ua(2) wb_rhs[OF wb d1] tb] d1 show ?thesis
      by (blast intro: typed_defeq.trans_eq)
  next
    case ub
    note d1 = unstick_step_sound[OF ub(1) tb]
    note d2 = K_defeq[OF ub(2) ta wb_rhs[OF wb d1]]
    from D_trans_any[OF wb d2 D_symm[OF d1]] show ?thesis .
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
      and lz: "lazy_delta C K \<Gamma> a1 b1"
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

text \<open>Soundness of one step of the normalisation that uses typing.\<close>

lemma whnf_step_sound:
  "well_behaved (env_of C) \<Longrightarrow> whnf_sound (env_of C) W \<Longrightarrow> chk_sound (env_of C) K \<Longrightarrow>
   whnf_step C W K \<Gamma> e = Some e' \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> e : \<tau> \<Longrightarrow>
   env_of C;map_of \<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
  by (rule whnf_step_sound_aux)

end

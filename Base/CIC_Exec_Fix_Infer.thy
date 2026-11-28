theory CIC_Exec_Fix_Infer
  imports CIC_Exec_Mono
begin

text \<open>
  The fuel-free functions for normalisation and inference satisfy the equations of their steps.
\<close>

section \<open>Results that no longer change from some fuel on\<close>

text \<open>\<open>evto f x\<close>: from some fuel on, \<open>f\<close> is \<open>x\<close>.\<close>
definition evto :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "evto f x \<equiv> eventually (\<lambda>n. f n = x) sequentially"

lemma evtoD: "evto (\<lambda>n. x) y \<Longrightarrow> x = y"
  by (simp add: evto_def)

lemma evto_const: "evto (\<lambda>n. c) c"
  by (simp add: evto_def)

lemma evto_case_option:
  assumes "evto a a'" "evto x x'" "\<And>v. evto (\<lambda>n. g n v) (g' v)"
  shows "evto (\<lambda>n. case a n of None \<Rightarrow> x n | Some v \<Rightarrow> g n v) (case a' of None \<Rightarrow> x' | Some v \<Rightarrow> g' v)"
proof (cases a')
  case None
  show ?thesis unfolding evto_def
    by (rule eventually_mono[OF eventually_conj[OF assms(1)[unfolded evto_def]
          assms(2)[unfolded evto_def]]]) (simp add: None)
next
  case (Some v)
  show ?thesis unfolding evto_def
    by (rule eventually_mono[OF eventually_conj[OF assms(1)[unfolded evto_def]
          assms(3)[of v, unfolded evto_def]]]) (simp add: Some)
qed

lemma evto_case_prod:
  assumes "\<And>x y. evto (\<lambda>n. h n x y) (h' x y)"
  shows "evto (\<lambda>n. case v of (x, y) \<Rightarrow> h n x y) (case v of (x, y) \<Rightarrow> h' x y)"
  by (cases v) (simp add: assms)

lemma evto_case_expr:
  assumes "\<And>x. evto (\<lambda>n. f1 n x) (g1 x)" "\<And>x. evto (\<lambda>n. f2 n x) (g2 x)"
    "\<And>x. evto (\<lambda>n. f3 n x) (g3 x)" "\<And>x y. evto (\<lambda>n. f4 n x y) (g4 x y)"
    "\<And>x y. evto (\<lambda>n. f5 n x y) (g5 x y)" "\<And>x y. evto (\<lambda>n. f6 n x y) (g6 x y)"
    "\<And>x y. evto (\<lambda>n. f7 n x y) (g7 x y)" "\<And>x y z w. evto (\<lambda>n. f8 n x y z w) (g8 x y z w)"
    "\<And>x. evto (\<lambda>n. f9 n x) (g9 x)" "\<And>x y z. evto (\<lambda>n. f10 n x y z) (g10 x y z)"
  shows "evto (\<lambda>n. case_expr (f1 n) (f2 n) (f3 n) (f4 n) (f5 n) (f6 n) (f7 n) (f8 n) (f9 n) (f10 n) v)
           (case_expr g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 v)"
  by (cases v) (simp_all add: assms)

lemma evto_if:
  assumes "evto c c'" "evto x x'" "evto y y'"
  shows "evto (\<lambda>n. if c n then x n else y n) (if c' then x' else y')"
  using assms unfolding evto_def by eventually_elim simp

lemma evto_conj:
  assumes "evto a a'" "evto b b'"
  shows "evto (\<lambda>n. a n \<and> b n) (a' \<and> b')"
  using assms unfolding evto_def by eventually_elim simp

lemma evto_disj:
  assumes "evto a a'" "evto b b'"
  shows "evto (\<lambda>n. a n \<or> b n) (a' \<or> b')"
  using assms unfolding evto_def by eventually_elim simp

lemma evto_not:
  assumes "evto a a'"
  shows "evto (\<lambda>n. \<not> a n) (\<not> a')"
  using assms unfolding evto_def by eventually_elim simp

lemma evto_eq:
  assumes "evto a a'" "evto b b'"
  shows "evto (\<lambda>n. a n = b n) (a' = b')"
  using assms unfolding evto_def by eventually_elim simp

section \<open>The functions for growing fuel reach the fuel-free ones\<close>

lemma evto_lim_opt:
  assumes iff: "\<And>r. L = Some r \<longleftrightarrow> (\<exists>n. f n = Some r)"
    and mono: "\<And>m n. m \<le> n \<Longrightarrow> le_opt (f m) (f n)"
  shows "evto f L"
proof (cases L)
  case None
  have "f n = None" for n
  proof (rule ccontr)
    assume "f n \<noteq> None"
    then obtain r where "f n = Some r" by auto
    with iff[of r] None show False by auto
  qed
  with None show ?thesis by (simp add: evto_def)
next
  case (Some r)
  with iff obtain n0 where n0: "f n0 = Some r" by blast
  have "f n = Some r" if "n0 \<le> n" for n
    using mono[OF that] n0 by (simp add: le_opt_def)
  with Some show ?thesis
    unfolding evto_def eventually_sequentially by auto
qed

lemma evto_core: "evto (\<lambda>n. w_core (whnf_fuel n C) e) (w_core (W_lim C) e)"
  using evto_lim_opt[where f = "\<lambda>n. w_core (whnf_fuel n C) e" and L = "w_core_lim C e"]
    w_core_lim_iff[of C e] whnf_fuel_mono[of _ _ C]
  by (simp add: W_lim_def whnf_le_def)

lemma evto_full: "evto (\<lambda>n. w_full (whnf_fuel n C) e) (w_full (W_lim C) e)"
  using evto_lim_opt[where f = "\<lambda>n. w_full (whnf_fuel n C) e" and L = "w_full_lim C e"]
    w_full_lim_iff[of C e] whnf_fuel_mono[of _ _ C]
  by (simp add: W_lim_def whnf_le_def)

lemma evto_infer: "evto (\<lambda>n. k_infer (checker C n) \<Gamma> e) (k_infer (K_lim C) \<Gamma> e)"
  using evto_lim_opt[where f = "\<lambda>n. k_infer (checker C n) \<Gamma> e" and L = "k_infer_lim C \<Gamma> e"]
    k_infer_lim_iff[of C \<Gamma> e] checker_mono[of _ _ C]
  by (simp add: K_lim_def chk_le_def)

lemma evto_isort: "evto (\<lambda>n. k_isort (checker C n) \<Gamma> e) (k_isort (K_lim C) \<Gamma> e)"
  using evto_lim_opt[where f = "\<lambda>n. k_isort (checker C n) \<Gamma> e" and L = "k_isort_lim C \<Gamma> e"]
    k_isort_lim_iff[of C \<Gamma> e] checker_mono[of _ _ C]
  by (simp add: K_lim_def chk_le_def)

lemma evto_defeq: "evto (\<lambda>n. k_defeq (checker C n) \<Gamma> a b) (k_defeq (K_lim C) \<Gamma> a b)"
proof (cases "k_defeq_lim C \<Gamma> a b")
  case True
  then obtain n0 where n0: "k_defeq (checker C n0) \<Gamma> a b"
    by (auto simp: k_defeq_lim_def)
  have "k_defeq (checker C n) \<Gamma> a b" if "n0 \<le> n" for n
    using checker_mono[OF that, of C] n0 by (simp add: chk_le_def)
  with True show ?thesis
    unfolding evto_def eventually_sequentially by (auto simp: K_lim_def)
next
  case False
  then have "\<not> k_defeq (checker C n) \<Gamma> a b" for n
    by (auto simp: k_defeq_lim_def)
  with False show ?thesis by (simp add: evto_def K_lim_def)
qed

lemma evto_whnf: "evto (\<lambda>n. k_whnf (checker C n) \<Gamma> e) (k_whnf (K_lim C) \<Gamma> e)"
  using evto_lim_opt[where f = "\<lambda>n. k_whnf (checker C n) \<Gamma> e" and L = "k_whnf_lim C \<Gamma> e"]
    k_whnf_lim_iff[of C \<Gamma> e] checker_mono[of _ _ C]
  by (simp add: K_lim_def chk_le_def)

lemmas evto_intros =
  evto_const evto_core evto_full evto_infer evto_isort evto_defeq evto_whnf
  evto_case_option evto_case_prod evto_case_expr evto_if evto_conj evto_disj evto_not evto_eq

section \<open>The steps\<close>

lemma evto_iota:
  assumes "\<And>q. evto (\<lambda>n. nrm n q) (nrm' q)"
  shows "evto (\<lambda>n. iota_step C (nrm n) t) (iota_step C nrm' t)"
  unfolding iota_step_def by (intro evto_intros assms)

lemma evto_w_core_step:
  "evto (\<lambda>n. w_core_step C (whnf_fuel n C) e) (w_core_step C (W_lim C) e)"
  unfolding w_core_step_def by (intro evto_intros evto_iota)

lemma evto_w_full_step:
  "evto (\<lambda>n. w_full_step C (whnf_fuel n C) e) (w_full_step C (W_lim C) e)"
  unfolding w_full_step_def by (intro evto_intros)

lemma evto_ensure_sort:
  "evto (\<lambda>n. ensure_sort (checker C n) \<Gamma> \<tau>) (ensure_sort (K_lim C) \<Gamma> \<tau>)"
  unfolding ensure_sort_def by (intro evto_intros)

lemma evto_ensure_pi:
  "evto (\<lambda>n. ensure_pi (checker C n) \<Gamma> F) (ensure_pi (K_lim C) \<Gamma> F)"
  unfolding ensure_pi_def by (intro evto_intros)

lemma evto_check_expr:
  "evto (\<lambda>n. check_expr (checker C n) \<Gamma> e A) (check_expr (K_lim C) \<Gamma> e A)"
  unfolding check_expr_def by (intro evto_intros)

lemma evto_infer_proj:
  "evto (\<lambda>n. infer_proj C (checker C n) \<Gamma> S i s) (infer_proj C (K_lim C) \<Gamma> S i s)"
  unfolding infer_proj_def by (intro evto_intros)

lemma evto_infer_step:
  "evto (\<lambda>n. infer_step C (whnf_fuel n C) (checker C n) \<Gamma> e)
     (infer_step C (W_lim C) (K_lim C) \<Gamma> e)"
  unfolding infer_step_def Let_def
  by (intro evto_intros evto_ensure_pi evto_check_expr evto_infer_proj)

lemma evto_isort_step:
  "evto (\<lambda>n. isort_step C (whnf_fuel n C) (checker C n) \<Gamma> T)
     (isort_step C (W_lim C) (K_lim C) \<Gamma> T)"
  unfolding isort_step_def by (intro evto_intros evto_ensure_sort)

lemma evto_major_K:
  "evto (\<lambda>n. major_K C (checker C n) \<Gamma> r mj) (major_K C (K_lim C) \<Gamma> r mj)"
  unfolding major_K_def Let_def by (intro evto_intros evto_check_expr)

lemma evto_unstick_step:
  "evto (\<lambda>n. unstick_step C (checker C n) \<Gamma> e) (unstick_step C (K_lim C) \<Gamma> e)"
  unfolding unstick_step_def by (intro evto_intros evto_major_K)

lemma evto_whnf_step:
  "evto (\<lambda>n. whnf_step C (whnf_fuel n C) (checker C n) \<Gamma> e)
     (whnf_step C (W_lim C) (K_lim C) \<Gamma> e)"
  unfolding whnf_step_def by (intro evto_intros evto_unstick_step)

section \<open>The equations\<close>

lemma evto_Suc: "evto f x \<Longrightarrow> evto (\<lambda>n. f (Suc n)) x"
  unfolding evto_def by (subst eventually_sequentially_Suc)

theorem w_core_lim_unfold: "w_core_lim C e = w_core_step C (W_lim C) e"
proof -
  have "evto (\<lambda>n. w_core (whnf_fuel (Suc n) C) e) (w_core (W_lim C) e)"
    by (rule evto_Suc[OF evto_core])
  with evto_w_core_step[of C e]
  have "evto (\<lambda>n::nat. w_core (W_lim C) e) (w_core_step C (W_lim C) e)"
    unfolding evto_def by eventually_elim (simp add: w_core_at_level del: whnf_fuel.simps)
  from evtoD[OF this] show ?thesis by (simp add: W_lim_def)
qed

theorem w_full_lim_unfold: "w_full_lim C e = w_full_step C (W_lim C) e"
proof -
  have "evto (\<lambda>n. w_full (whnf_fuel (Suc n) C) e) (w_full (W_lim C) e)"
    by (rule evto_Suc[OF evto_full])
  with evto_w_full_step[of C e]
  have "evto (\<lambda>n::nat. w_full (W_lim C) e) (w_full_step C (W_lim C) e)"
    unfolding evto_def by eventually_elim (simp add: w_full_at_level del: whnf_fuel.simps)
  from evtoD[OF this] show ?thesis by (simp add: W_lim_def)
qed

theorem k_infer_lim_unfold: "k_infer_lim C \<Gamma> e = infer_step C (W_lim C) (K_lim C) \<Gamma> e"
proof -
  let ?step = "infer_step C (W_lim C) (K_lim C) \<Gamma> e"
  have "evto (\<lambda>n. k_infer (checker C (Suc n)) \<Gamma> e) (k_infer (K_lim C) \<Gamma> e)"
    by (rule evto_Suc[OF evto_infer])
  with evto_infer_step[of C \<Gamma> e]
  have "evto (\<lambda>n::nat. le_opt ?step (k_infer (K_lim C) \<Gamma> e)) True"
    unfolding evto_def
  proof eventually_elim
    case (elim n)
    with infer_at_level[of C n \<Gamma> e] show ?case by simp
  qed
  from evtoD[OF this] have le: "le_opt ?step (k_infer_lim C \<Gamma> e)"
    by (simp add: K_lim_def)
  have ge: "?step = Some r" if "k_infer_lim C \<Gamma> e = Some r" for r
  proof -
    from that obtain n where n: "k_infer (checker C n) \<Gamma> e = Some r"
      using k_infer_lim_iff by blast
    show ?thesis
    proof (cases n)
      case 0
      with n show ?thesis by (simp add: checker_def)
    next
      case (Suc m)
      with n have "infer_step C (whnf_fuel (Suc m) C) (chk_fuel m C (whnf_fuel (Suc m) C)) \<Gamma> e = Some r"
        by (simp add: checker_def Let_def)
      with infer_step_mono[OF whnf_le_lim inner_le_lim, of C "Suc m" C m C \<Gamma> e] show ?thesis
        by (simp add: le_opt_def)
    qed
  qed
  show ?thesis
  proof (cases "k_infer_lim C \<Gamma> e")
    case None
    with le show ?thesis by (auto simp: le_opt_def)
  next
    case (Some r)
    with ge show ?thesis by simp
  qed
qed

theorem k_isort_lim_unfold: "k_isort_lim C \<Gamma> T = isort_step C (W_lim C) (K_lim C) \<Gamma> T"
proof -
  let ?step = "isort_step C (W_lim C) (K_lim C) \<Gamma> T"
  have "evto (\<lambda>n. k_isort (checker C (Suc n)) \<Gamma> T) (k_isort (K_lim C) \<Gamma> T)"
    by (rule evto_Suc[OF evto_isort])
  with evto_isort_step[of C \<Gamma> T]
  have "evto (\<lambda>n::nat. le_opt ?step (k_isort (K_lim C) \<Gamma> T)) True"
    unfolding evto_def
  proof eventually_elim
    case (elim n)
    with isort_at_level[of C n \<Gamma> T] show ?case by simp
  qed
  from evtoD[OF this] have le: "le_opt ?step (k_isort_lim C \<Gamma> T)"
    by (simp add: K_lim_def)
  have ge: "?step = Some r" if "k_isort_lim C \<Gamma> T = Some r" for r
  proof -
    from that obtain n where n: "k_isort (checker C n) \<Gamma> T = Some r"
      using k_isort_lim_iff by blast
    show ?thesis
    proof (cases n)
      case 0
      with n show ?thesis by (simp add: checker_def)
    next
      case (Suc m)
      with n have "isort_step C (whnf_fuel (Suc m) C) (chk_fuel m C (whnf_fuel (Suc m) C)) \<Gamma> T = Some r"
        by (simp add: checker_def Let_def)
      with isort_step_mono[OF whnf_le_lim inner_le_lim, of C "Suc m" C m C \<Gamma> T] show ?thesis
        by (simp add: le_opt_def)
    qed
  qed
  show ?thesis
  proof (cases "k_isort_lim C \<Gamma> T")
    case None
    with le show ?thesis by (auto simp: le_opt_def)
  next
    case (Some r)
    with ge show ?thesis by simp
  qed
qed

text \<open>A successful check without fuel succeeds with some fuel.\<close>

lemma check_expr_lim_fuel:
  "check_expr (K_lim C) \<Gamma> e A \<Longrightarrow> \<exists>n. check_expr (checker C n) \<Gamma> e A"
  using evto_check_expr[of C \<Gamma> e A]
  unfolding evto_def eventually_sequentially by auto

theorem k_whnf_lim_unfold: "k_whnf_lim C \<Gamma> e = whnf_step C (W_lim C) (K_lim C) \<Gamma> e"
proof -
  let ?step = "whnf_step C (W_lim C) (K_lim C) \<Gamma> e"
  have "evto (\<lambda>n. k_whnf (checker C (Suc n)) \<Gamma> e) (k_whnf (K_lim C) \<Gamma> e)"
    by (rule evto_Suc[OF evto_whnf])
  with evto_whnf_step[of C \<Gamma> e]
  have "evto (\<lambda>n::nat. le_opt ?step (k_whnf (K_lim C) \<Gamma> e)) True"
    unfolding evto_def
  proof eventually_elim
    case (elim n)
    with whnf_at_level[of C n \<Gamma> e] show ?case by simp
  qed
  from evtoD[OF this] have le: "le_opt ?step (k_whnf_lim C \<Gamma> e)"
    by (simp add: K_lim_def)
  have ge: "?step = Some r" if "k_whnf_lim C \<Gamma> e = Some r" for r
  proof -
    from that obtain n where n: "k_whnf (checker C n) \<Gamma> e = Some r"
      using k_whnf_lim_iff by blast
    show ?thesis
    proof (cases n)
      case 0
      with n show ?thesis by (simp add: checker_def)
    next
      case (Suc m)
      with n have "whnf_step C (whnf_fuel (Suc m) C) (chk_fuel m C (whnf_fuel (Suc m) C)) \<Gamma> e = Some r"
        by (simp add: checker_def Let_def)
      with whnf_step_mono[OF whnf_le_lim inner_le_lim, of C "Suc m" C m C \<Gamma> e] show ?thesis
        by (simp add: le_opt_def)
    qed
  qed
  show ?thesis
  proof (cases "k_whnf_lim C \<Gamma> e")
    case None
    with le show ?thesis by (auto simp: le_opt_def)
  next
    case (Some r)
    with ge show ?thesis by simp
  qed
qed

end

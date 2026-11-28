theory CIC_Exec_Fix_Defeq
  imports CIC_Exec_Mono
begin

text \<open>The fuel-free equality test satisfies the equation of its step.\<close>

section \<open>Every query stabilises\<close>

text \<open>
  For a fixed argument, the answer for fuel \<open>n\<close> is the fuel-free answer from some \<open>n\<close> on. A
  test asks finitely many such queries, so it stabilises as well; \<open>eventually_elim\<close> combines
  the finitely many facts.
\<close>

lemma stab_infer:
  "eventually (\<lambda>n. k_infer (checker C n) \<Gamma> e = k_infer_lim C \<Gamma> e) sequentially"
proof (cases "k_infer_lim C \<Gamma> e")
  case None
  then have "k_infer (checker C n) \<Gamma> e = None" for n
    by (metis k_infer_lim_iff not_Some_eq)
  with None show ?thesis by simp
next
  case (Some r)
  then obtain m where m: "k_infer (checker C m) \<Gamma> e = Some r"
    using k_infer_lim_iff by blast
  have "k_infer (checker C n) \<Gamma> e = Some r" if "m \<le> n" for n
  proof -
    from checker_mono[OF that, of C]
    have "le_opt (k_infer (checker C m) \<Gamma> e) (k_infer (checker C n) \<Gamma> e)"
      by (simp add: chk_le_def)
    with m show ?thesis by (simp add: le_opt_def)
  qed
  with Some show ?thesis by (auto simp: eventually_sequentially)
qed

lemma stab_isort:
  "eventually (\<lambda>n. k_isort (checker C n) \<Gamma> e = k_isort_lim C \<Gamma> e) sequentially"
proof (cases "k_isort_lim C \<Gamma> e")
  case None
  then have "k_isort (checker C n) \<Gamma> e = None" for n
    by (metis k_isort_lim_iff not_Some_eq)
  with None show ?thesis by simp
next
  case (Some r)
  then obtain m where m: "k_isort (checker C m) \<Gamma> e = Some r"
    using k_isort_lim_iff by blast
  have "k_isort (checker C n) \<Gamma> e = Some r" if "m \<le> n" for n
  proof -
    from checker_mono[OF that, of C]
    have "le_opt (k_isort (checker C m) \<Gamma> e) (k_isort (checker C n) \<Gamma> e)"
      by (simp add: chk_le_def)
    with m show ?thesis by (simp add: le_opt_def)
  qed
  with Some show ?thesis by (auto simp: eventually_sequentially)
qed

lemma stab_defeq:
  "eventually (\<lambda>n. k_defeq (checker C n) \<Gamma> a b = k_defeq_lim C \<Gamma> a b) sequentially"
proof (cases "k_defeq_lim C \<Gamma> a b")
  case False
  then show ?thesis by (simp add: k_defeq_lim_def)
next
  case True
  then obtain m where m: "k_defeq (checker C m) \<Gamma> a b"
    by (auto simp: k_defeq_lim_def)
  have "k_defeq (checker C n) \<Gamma> a b" if "m \<le> n" for n
    using checker_mono[OF that, of C] m by (simp add: chk_le_def)
  with True show ?thesis by (auto simp: eventually_sequentially)
qed

lemma stab_core:
  "eventually (\<lambda>n. w_core (whnf_fuel n C) e = w_core_lim C e) sequentially"
proof (cases "w_core_lim C e")
  case None
  then have "w_core (whnf_fuel n C) e = None" for n
    by (metis w_core_lim_iff not_Some_eq)
  with None show ?thesis by simp
next
  case (Some r)
  then obtain m where m: "w_core (whnf_fuel m C) e = Some r"
    using w_core_lim_iff by blast
  have "w_core (whnf_fuel n C) e = Some r" if "m \<le> n" for n
  proof -
    from whnf_fuel_mono[OF that, of C]
    have "le_opt (w_core (whnf_fuel m C) e) (w_core (whnf_fuel n C) e)"
      by (simp add: whnf_le_def)
    with m show ?thesis by (simp add: le_opt_def)
  qed
  with Some show ?thesis by (auto simp: eventually_sequentially)
qed

lemma stab_full:
  "eventually (\<lambda>n. w_full (whnf_fuel n C) e = w_full_lim C e) sequentially"
proof (cases "w_full_lim C e")
  case None
  then have "w_full (whnf_fuel n C) e = None" for n
    by (metis w_full_lim_iff not_Some_eq)
  with None show ?thesis by simp
next
  case (Some r)
  then obtain m where m: "w_full (whnf_fuel m C) e = Some r"
    using w_full_lim_iff by blast
  have "w_full (whnf_fuel n C) e = Some r" if "m \<le> n" for n
  proof -
    from whnf_fuel_mono[OF that, of C]
    have "le_opt (w_full (whnf_fuel m C) e) (w_full (whnf_fuel n C) e)"
      by (simp add: whnf_le_def)
    with m show ?thesis by (simp add: le_opt_def)
  qed
  with Some show ?thesis by (auto simp: eventually_sequentially)
qed

lemma lim_sel [simp]:
  "w_core (W_lim C) = w_core_lim C" "w_full (W_lim C) = w_full_lim C"
  "k_infer (K_lim C) = k_infer_lim C" "k_isort (K_lim C) = k_isort_lim C"
  "k_defeq (K_lim C) = k_defeq_lim C"
  by (simp_all add: W_lim_def K_lim_def)

section \<open>The parts of the test stabilise\<close>

lemma stab_ensure_pi:
  "eventually (\<lambda>n. ensure_pi (whnf_fuel n C) (checker C n) \<Gamma> F = 
                    ensure_pi (W_lim C) (K_lim C) \<Gamma> F) sequentially"
proof (cases "\<exists>A B. F = ForallE A B")
  case True
  then show ?thesis by (auto simp: ensure_pi_def)
next
  case False
  then have eq: "ensure_pi W K \<Gamma> F = (case w_full W F of
        Some (ForallE A B) \<Rightarrow> if k_isort K \<Gamma> F \<noteq> None then Some (A, B) else None
      | _ \<Rightarrow> None)" for W K
    by (cases F) (auto simp: ensure_pi_def)
  from stab_full[of C F] stab_isort[of C \<Gamma> F] show ?thesis
    by eventually_elim (simp add: eq cong: option.case_cong expr.case_cong)
qed

lemma stab_proof_irrel:
  "eventually (\<lambda>n. proof_irrel (checker C n) \<Gamma> a b = proof_irrel (K_lim C) \<Gamma> a b) sequentially"
proof (cases "k_infer_lim C \<Gamma> a")
  case None
  from stab_infer[of C \<Gamma> a] show ?thesis
    by eventually_elim (simp add: proof_irrel_def None)
next
  case P: (Some P)
  show ?thesis
  proof (cases "k_isort_lim C \<Gamma> P")
    case None
    from stab_infer[of C \<Gamma> a] stab_isort[of C \<Gamma> P] show ?thesis
      by eventually_elim (simp add: proof_irrel_def P None)
  next
    case l: (Some l)
    show ?thesis
    proof (cases "k_infer_lim C \<Gamma> b")
      case None
      from stab_infer[of C \<Gamma> a] stab_isort[of C \<Gamma> P] stab_infer[of C \<Gamma> b] show ?thesis
        by eventually_elim (simp add: proof_irrel_def P l None)
    next
      case (Some P')
      from stab_infer[of C \<Gamma> a] stab_isort[of C \<Gamma> P] stab_infer[of C \<Gamma> b]
        stab_isort[of C \<Gamma> P'] stab_defeq[of C \<Gamma> P' P] 
      show ?thesis
        by eventually_elim (simp add: proof_irrel_def P l Some)
    qed
  qed
qed

lemma stab_list_all2:
  "eventually (\<lambda>n. list_all2 (k_defeq (checker C n) \<Gamma>) as bs =
                    list_all2 (k_defeq_lim C \<Gamma>) as bs) sequentially"
proof (induction as bs rule: list_induct2')
  case (4 x xs y ys)
  from this stab_defeq[of C \<Gamma> x y] show ?case
    by eventually_elim simp
qed simp_all

lemma stab_spine_eq:
  "eventually (\<lambda>n. spine_eq (checker C n) \<Gamma> a b = spine_eq (K_lim C) \<Gamma> a b) sequentially"
  using stab_defeq[of C \<Gamma> "fst (strip_app a)" "fst (strip_app b)"]
    stab_list_all2[of C \<Gamma> "snd (strip_app a)" "snd (strip_app b)"]
  by eventually_elim (simp add: spine_eq_def case_prod_beta)

lemma stab_eta_eq:
  "eventually (\<lambda>n. eta_eq (whnf_fuel n C) (checker C n) \<Gamma> e lam =
                    eta_eq (W_lim C) (K_lim C) \<Gamma> e lam) sequentially"
  using stab_infer[of C \<Gamma> e]
    stab_ensure_pi[of C \<Gamma> "the (k_infer_lim C \<Gamma> e)"]
    stab_defeq[of C \<Gamma>
      "Lam (fst (the (ensure_pi (W_lim C) (K_lim C) \<Gamma> (the (k_infer_lim C \<Gamma> e)))))
           (App e (BVar 0))" lam]
  by eventually_elim (auto simp: eta_eq_def split: option.splits prod.splits)

lemma stab_lit_eq:
  "eventually (\<lambda>n. lit_eq (checker C n) \<Gamma> l other = lit_eq (K_lim C) \<Gamma> l other) sequentially"
  using stab_defeq[of C \<Gamma> "lit_unfold l" other]
  by eventually_elim (simp add: lit_eq_def split: expr.splits)

lemma stab_binder_eq:
  "eventually (\<lambda>n. binder_eq is_pi (checker C n) \<Gamma> A t A' t' =
                    binder_eq is_pi (K_lim C) \<Gamma> A t A' t') sequentially"
  using stab_defeq[of C \<Gamma> A A']
    stab_isort[of C "(fresh \<Gamma> [t, t'], A) # \<Gamma>" "inst0 t (FVar (fresh \<Gamma> [t, t']))"]
    stab_infer[of C "(fresh \<Gamma> [t, t'], A) # \<Gamma>" "inst0 t (FVar (fresh \<Gamma> [t, t']))"]
    stab_infer[of C "(fresh \<Gamma> [t, t'], A) # \<Gamma>" "inst0 t' (FVar (fresh \<Gamma> [t, t']))"]
    stab_defeq[of C "(fresh \<Gamma> [t, t'], A) # \<Gamma>" "inst0 t (FVar (fresh \<Gamma> [t, t']))"
      "inst0 t' (FVar (fresh \<Gamma> [t, t']))"]
  by eventually_elim (simp add: binder_eq_def Let_def)

lemma stab_same_shape:
  "eventually (\<lambda>n. same_shape (checker C n) \<Gamma> a b = same_shape (K_lim C) \<Gamma> a b) sequentially"
  using
    stab_binder_eq[of True C \<Gamma>
      "case a of ForallE A t \<Rightarrow> A | _ \<Rightarrow> a" "case a of ForallE A t \<Rightarrow> t | _ \<Rightarrow> a"
      "case b of ForallE A t \<Rightarrow> A | _ \<Rightarrow> b" "case b of ForallE A t \<Rightarrow> t | _ \<Rightarrow> b"]
    stab_defeq[of C \<Gamma> "case a of Proj S i s \<Rightarrow> s | _ \<Rightarrow> a" "case b of Proj S i s \<Rightarrow> s | _ \<Rightarrow> b"]
    stab_spine_eq[of C \<Gamma> a b]
  by eventually_elim (simp add: same_shape_def split: expr.splits)

lemma stab_structural:
  "eventually (\<lambda>n. structural (whnf_fuel n C) (checker C n) \<Gamma> a b =
                    structural (W_lim C) (K_lim C) \<Gamma> a b) sequentially"
  using
    stab_binder_eq[of False C \<Gamma>
      "case a of Lam A t \<Rightarrow> A | _ \<Rightarrow> a" "case a of Lam A t \<Rightarrow> t | _ \<Rightarrow> a"
      "case b of Lam A t \<Rightarrow> A | _ \<Rightarrow> b" "case b of Lam A t \<Rightarrow> t | _ \<Rightarrow> b"]
    stab_eta_eq[of C \<Gamma> b a] stab_eta_eq[of C \<Gamma> a b]
    stab_lit_eq[of C \<Gamma> "case a of Lit l \<Rightarrow> l | _ \<Rightarrow> undefined" b]
    stab_lit_eq[of C \<Gamma> "case b of Lit l \<Rightarrow> l | _ \<Rightarrow> undefined" a]
    stab_same_shape[of C \<Gamma> a b]
  by eventually_elim (simp add: structural_def split: expr.splits)

lemma stab_lazy_delta:
  "eventually (\<lambda>n. lazy_delta C (whnf_fuel n C) (checker C n) \<Gamma> a b = 
                    lazy_delta C (W_lim C) (K_lim C) \<Gamma> a b) sequentially"
proof -
  have left: "eventually (\<lambda>n. 
      (case unfold_def C a of Some a' \<Rightarrow> k_defeq (checker C n) \<Gamma> a' b | None \<Rightarrow> False) =
      (case unfold_def C a of Some a' \<Rightarrow> k_defeq_lim C \<Gamma> a' b | None \<Rightarrow> False)) sequentially"
  proof (cases "unfold_def C a")
    case (Some a')
    with stab_defeq[of C \<Gamma> a' b] show ?thesis by simp
  qed simp
  have right: "eventually (\<lambda>n. 
      (case unfold_def C b of Some b' \<Rightarrow> k_defeq (checker C n) \<Gamma> a b' | None \<Rightarrow> False) =
      (case unfold_def C b of Some b' \<Rightarrow> k_defeq_lim C \<Gamma> a b' | None \<Rightarrow> False)) sequentially"
  proof (cases "unfold_def C b")
    case (Some b')
    with stab_defeq[of C \<Gamma> a b'] show ?thesis by simp
  qed simp
  have both: "eventually (\<lambda>n. 
      (case unfold_def C a of 
         Some a' \<Rightarrow> (case unfold_def C b of 
             Some b' \<Rightarrow> k_defeq (checker C n) \<Gamma> a' b' | None \<Rightarrow> False) 
       | None \<Rightarrow> False) =
      (case unfold_def C a of 
         Some a' \<Rightarrow> (case unfold_def C b of 
             Some b' \<Rightarrow> k_defeq_lim C \<Gamma> a' b' | None \<Rightarrow> False) 
       | None \<Rightarrow> False)) sequentially"
  proof (cases "unfold_def C a")
    case a': (Some a')
    show ?thesis
    proof (cases "unfold_def C b")
      case (Some b')
      with a' stab_defeq[of C \<Gamma> a' b'] show ?thesis by simp
    qed (simp add: a')
  qed simp
  from left right both stab_structural[of C \<Gamma> a b] stab_spine_eq[of C \<Gamma> a b] show ?thesis
    by eventually_elim (simp add: lazy_delta_def Let_def cong: option.case_cong if_cong)
qed

lemma stab_defeq_step:
  "eventually (\<lambda>n. defeq_step C (whnf_fuel n C) (checker C n) \<Gamma> a b =
                    defeq_step C (W_lim C) (K_lim C) \<Gamma> a b) sequentially"
  using stab_proof_irrel[of C \<Gamma> a b] stab_core[of C a] stab_core[of C b]
    stab_lazy_delta[of C \<Gamma> "the (w_core_lim C a)" "the (w_core_lim C b)"]
  by eventually_elim (auto simp: defeq_step_def split: option.splits)

section \<open>The equation\<close>

theorem k_defeq_lim_unfold:
  "k_defeq_lim C \<Gamma> a b = defeq_step C (W_lim C) (K_lim C) \<Gamma> a b"
proof
  assume "k_defeq_lim C \<Gamma> a b"
  then obtain n where n: "k_defeq (checker C n) \<Gamma> a b"
    by (auto simp: k_defeq_lim_def)
  show "defeq_step C (W_lim C) (K_lim C) \<Gamma> a b"
  proof (cases n)
    case 0
    with n show ?thesis by (simp add: checker_def)
  next
    case (Suc m)
    with n have "defeq_step C (whnf_fuel (Suc m) C) (chk_fuel m C (whnf_fuel (Suc m) C)) \<Gamma> a b"
      by (simp add: checker_def Let_def)
    then show ?thesis
      by (rule defeq_step_mono[OF whnf_le_lim inner_le_lim])
  qed
next
  assume "defeq_step C (W_lim C) (K_lim C) \<Gamma> a b"
  with stab_defeq_step[of C \<Gamma> a b]
  obtain n where "defeq_step C (whnf_fuel n C) (checker C n) \<Gamma> a b"
    by (auto simp: eventually_sequentially)
  then have "k_defeq (checker C (Suc n)) \<Gamma> a b"
    by (rule defeq_at_level)
  then show "k_defeq_lim C \<Gamma> a b"
    by (auto simp: k_defeq_lim_def)
qed

end

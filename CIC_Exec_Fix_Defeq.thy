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

lemma stab_whnf:
  "eventually (\<lambda>n. k_whnf (checker C n) \<Gamma> e = k_whnf_lim C \<Gamma> e) sequentially"
proof (cases "k_whnf_lim C \<Gamma> e")
  case None
  then have "k_whnf (checker C n) \<Gamma> e = None" for n
    by (metis k_whnf_lim_iff not_Some_eq)
  with None show ?thesis by simp
next
  case (Some r)
  then obtain m where m: "k_whnf (checker C m) \<Gamma> e = Some r"
    using k_whnf_lim_iff by blast
  have "k_whnf (checker C n) \<Gamma> e = Some r" if "m \<le> n" for n
  proof -
    from checker_mono[OF that, of C]
    have "le_opt (k_whnf (checker C m) \<Gamma> e) (k_whnf (checker C n) \<Gamma> e)"
      by (simp add: chk_le_def)
    with m show ?thesis by (simp add: le_opt_def)
  qed
  with Some show ?thesis by (auto simp: eventually_sequentially)
qed

lemma lim_sel [simp]:
  "w_core (W_lim C) = w_core_lim C" "w_full (W_lim C) = w_full_lim C"
  "k_infer (K_lim C) = k_infer_lim C" "k_isort (K_lim C) = k_isort_lim C"
  "k_defeq (K_lim C) = k_defeq_lim C" "k_whnf (K_lim C) = k_whnf_lim C"
  by (simp_all add: W_lim_def K_lim_def)

section \<open>The parts of the test stabilise\<close>

lemma stab_ensure_pi:
  "eventually (\<lambda>n. ensure_pi (checker C n) \<Gamma> F = ensure_pi (K_lim C) \<Gamma> F) sequentially"
  using stab_isort[of C \<Gamma> F] stab_whnf[of C \<Gamma> F]
  by eventually_elim (cases F; simp add: ensure_pi_def cong: option.case_cong)

lemma stab_check_expr:
  "eventually (\<lambda>n. check_expr (checker C n) \<Gamma> e A = check_expr (K_lim C) \<Gamma> e A) sequentially"
proof (cases "k_infer_lim C \<Gamma> e")
  case None
  from stab_infer[of C \<Gamma> e] show ?thesis
    by eventually_elim (simp add: check_expr_def None)
next
  case (Some A')
  from stab_infer[of C \<Gamma> e] stab_isort[of C \<Gamma> A'] stab_infer[of C \<Gamma> A] stab_defeq[of C \<Gamma> A' A]
  show ?thesis
    by eventually_elim (simp add: check_expr_def Some)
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

lemma stab_major_K:
  "eventually (\<lambda>n. major_K C (checker C n) \<Gamma> r mj = major_K C (K_lim C) \<Gamma> r mj) sequentially"
proof (cases "c_krec C r")
  case None
  then show ?thesis by (simp add: major_K_def)
next
  case kr: (Some x)
  obtain I k np where x: "x = (I, k, np)" by (cases x)
  show ?thesis
  proof (cases "k_infer_lim C \<Gamma> mj")
    case None
    from stab_infer[of C \<Gamma> mj] show ?thesis
      by eventually_elim (simp add: major_K_def kr x None)
  next
    case T: (Some T)
    show ?thesis
    proof (cases "k_isort_lim C \<Gamma> T")
      case None
      from stab_infer[of C \<Gamma> mj] stab_isort[of C \<Gamma> T] show ?thesis
        by eventually_elim (simp add: major_K_def kr x T None)
    next
      case l: (Some l)
      show ?thesis
      proof (cases "k_whnf_lim C \<Gamma> T")
        case None
        from stab_infer[of C \<Gamma> mj] stab_isort[of C \<Gamma> T] stab_whnf[of C \<Gamma> T] show ?thesis
          by eventually_elim (simp add: major_K_def kr x T l None)
      next
        case T': (Some T')
        obtain h targs where st: "strip_app T' = (h, targs)" by (cases "strip_app T'")
        show ?thesis
        proof (cases "\<exists>I' ls. h = Const I' ls")
          case False
          from stab_infer[of C \<Gamma> mj] stab_isort[of C \<Gamma> T] stab_whnf[of C \<Gamma> T] show ?thesis
            by eventually_elim (cases h; use False in \<open>simp add: major_K_def kr x T l T' st\<close>)
        next
          case True
          then obtain I' ls where h: "h = Const I' ls" by blast
          from stab_infer[of C \<Gamma> mj] stab_isort[of C \<Gamma> T] stab_whnf[of C \<Gamma> T]
            stab_check_expr[of C \<Gamma> "mkApps (Const k ls) (take np targs)" T']
          show ?thesis
            by eventually_elim (simp add: major_K_def kr x T l T' st h Let_def)
        qed
      qed
    qed
  qed
qed

text \<open>The part of \<open>unstick_step\<close> for a term that is not a projection.\<close>
definition unstick_nonproj :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option option" where
  "unstick_nonproj C K \<Gamma> e \<equiv> (case strip_app e of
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

lemma unstick_step_alt:
  "unstick_step C K \<Gamma> e = (case e of
      Proj S i s \<Rightarrow> (case k_whnf K \<Gamma> s of
          None \<Rightarrow> None
        | Some s' \<Rightarrow> Some (if s' \<noteq> s then Some (Proj S i s') else None))
    | _ \<Rightarrow> unstick_nonproj C K \<Gamma> e)"
  by (cases e) (simp_all add: unstick_step_def unstick_nonproj_def)

lemma stab_unstick_nonproj:
  "eventually (\<lambda>n. unstick_nonproj C (checker C n) \<Gamma> e = unstick_nonproj C (K_lim C) \<Gamma> e) sequentially"
proof -
  obtain h as where st: "strip_app e = (h, as)" by (cases "strip_app e")
  show ?thesis
  proof (cases "\<exists>r us. h = Const r us")
    case False
    then have "unstick_nonproj C K \<Gamma> e = Some None" for K
      by (cases h) (simp_all add: unstick_nonproj_def st)
    then show ?thesis by simp
  next
    case True
    then obtain r us where h: "h = Const r us" by blast
    show ?thesis
    proof (cases "c_strict C r")
      case None
      then show ?thesis by (simp add: unstick_nonproj_def st h)
    next
      case (Some m)
      show ?thesis
      proof (cases "m < length as")
        case False
        then show ?thesis by (simp add: unstick_nonproj_def st h Some)
      next
        case True
        from stab_major_K[of C \<Gamma> r "as ! m"] stab_whnf[of C \<Gamma> "as ! m"] show ?thesis
          by eventually_elim (simp add: unstick_nonproj_def st h Some True cong: option.case_cong)
      qed
    qed
  qed
qed

lemma stab_unstick:
  "eventually (\<lambda>n. unstick_step C (checker C n) \<Gamma> e = unstick_step C (K_lim C) \<Gamma> e) sequentially"
proof (cases "\<exists>S i s. e = Proj S i s")
  case True
  then obtain S i s where e: "e = Proj S i s" by blast
  from stab_whnf[of C \<Gamma> s] show ?thesis
    by eventually_elim (simp add: unstick_step_alt e)
next
  case False
  then have "unstick_step C K \<Gamma> e = unstick_nonproj C K \<Gamma> e" for K
    by (cases e) (simp_all add: unstick_step_alt)
  with stab_unstick_nonproj[of C \<Gamma> e] show ?thesis by simp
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
  "eventually (\<lambda>n. eta_eq (checker C n) \<Gamma> e lam = eta_eq (K_lim C) \<Gamma> e lam) sequentially"
  using stab_infer[of C \<Gamma> e]
    stab_ensure_pi[of C \<Gamma> "the (k_infer_lim C \<Gamma> e)"]
    stab_defeq[of C \<Gamma>
      "Lam (fst (the (ensure_pi (K_lim C) \<Gamma> (the (k_infer_lim C \<Gamma> e)))))
           (App e (BVar 0))" lam]
  by eventually_elim (auto simp: eta_eq_def split: option.splits prod.splits)

lemma stab_eta_struct:
  "eventually (\<lambda>n. eta_struct C (checker C n) \<Gamma> t s = eta_struct C (K_lim C) \<Gamma> t s) sequentially"
proof (cases "k_infer_lim C \<Gamma> t")
  case None
  from stab_infer[of C \<Gamma> t] show ?thesis
    by eventually_elim (simp add: eta_struct_def None)
next
  case T': (Some T')
  show ?thesis
  proof (cases "k_isort_lim C \<Gamma> T'")
    case None
    from stab_infer[of C \<Gamma> t] stab_isort[of C \<Gamma> T'] show ?thesis
      by eventually_elim (simp add: eta_struct_def T' None)
  next
    case l: (Some l)
    show ?thesis
    proof (cases "k_whnf_lim C \<Gamma> T'")
      case None
      from stab_infer[of C \<Gamma> t] stab_isort[of C \<Gamma> T'] stab_whnf[of C \<Gamma> T'] show ?thesis
        by eventually_elim (simp add: eta_struct_def T' l None)
    next
      case T: (Some T)
      obtain h as where st: "strip_app T = (h, as)" by (cases "strip_app T")
      show ?thesis
      proof (cases "\<exists>S us. h = Const S us")
        case False
        from stab_infer[of C \<Gamma> t] stab_isort[of C \<Gamma> T'] stab_whnf[of C \<Gamma> T'] show ?thesis
          by eventually_elim (cases h; use False in \<open>simp add: eta_struct_def T' l T st\<close>)
      next
        case True
        then obtain S us where h: "h = Const S us" by blast
        show ?thesis
        proof (cases "c_struct C S")
          case None
          from stab_infer[of C \<Gamma> t] stab_isort[of C \<Gamma> T'] stab_whnf[of C \<Gamma> T'] show ?thesis
            by eventually_elim (simp add: eta_struct_def T' l T st h None)
        next
          case cs: (Some y)
          obtain ctor np nf where y: "y = (ctor, np, nf)" by (cases y)
          let ?ex = "mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf])"
          from stab_infer[of C \<Gamma> t] stab_isort[of C \<Gamma> T'] stab_whnf[of C \<Gamma> T']
            stab_check_expr[of C \<Gamma> ?ex T] stab_check_expr[of C \<Gamma> s T] stab_spine_eq[of C \<Gamma> ?ex s]
          show ?thesis
            by eventually_elim
               (simp add: eta_struct_def T' l T st h cs y Let_def cong: expr.case_cong)
        qed
      qed
    qed
  qed
qed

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
  "eventually (\<lambda>n. structural C (checker C n) \<Gamma> a b = structural C (K_lim C) \<Gamma> a b) sequentially"
  using
    stab_binder_eq[of False C \<Gamma>
      "case a of Lam A t \<Rightarrow> A | _ \<Rightarrow> a" "case a of Lam A t \<Rightarrow> t | _ \<Rightarrow> a"
      "case b of Lam A t \<Rightarrow> A | _ \<Rightarrow> b" "case b of Lam A t \<Rightarrow> t | _ \<Rightarrow> b"]
    stab_eta_eq[of C \<Gamma> b a] stab_eta_eq[of C \<Gamma> a b]
    stab_lit_eq[of C \<Gamma> "case a of Lit l \<Rightarrow> l | _ \<Rightarrow> undefined" b]
    stab_lit_eq[of C \<Gamma> "case b of Lit l \<Rightarrow> l | _ \<Rightarrow> undefined" a]
    stab_same_shape[of C \<Gamma> a b]
    stab_eta_struct[of C \<Gamma> a b] stab_eta_struct[of C \<Gamma> b a]
  by eventually_elim (simp add: structural_def split: expr.splits)

lemma stab_lazy_delta:
  "eventually (\<lambda>n. lazy_delta C (checker C n) \<Gamma> a b = lazy_delta C (K_lim C) \<Gamma> a b) sequentially"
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
  have ul: "eventually (\<lambda>n.
      (case unstick_step C (checker C n) \<Gamma> a of
         Some (Some a') \<Rightarrow> k_defeq (checker C n) \<Gamma> a' b | _ \<Rightarrow> False) =
      (case unstick_step C (K_lim C) \<Gamma> a of
         Some (Some a') \<Rightarrow> k_defeq_lim C \<Gamma> a' b | _ \<Rightarrow> False)) sequentially"
  proof (cases "unstick_step C (K_lim C) \<Gamma> a")
    case None
    from stab_unstick[of C \<Gamma> a] show ?thesis
      by eventually_elim (simp add: None)
  next
    case (Some r)
    show ?thesis
    proof (cases r)
      case None
      from stab_unstick[of C \<Gamma> a] show ?thesis
        by eventually_elim (simp add: Some None)
    next
      case inner: (Some a')
      from stab_unstick[of C \<Gamma> a] stab_defeq[of C \<Gamma> a' b] show ?thesis
        by eventually_elim (simp add: Some inner)
    qed
  qed
  have ur: "eventually (\<lambda>n.
      (case unstick_step C (checker C n) \<Gamma> b of
         Some (Some b') \<Rightarrow> k_defeq (checker C n) \<Gamma> a b' | _ \<Rightarrow> False) =
      (case unstick_step C (K_lim C) \<Gamma> b of
         Some (Some b') \<Rightarrow> k_defeq_lim C \<Gamma> a b' | _ \<Rightarrow> False)) sequentially"
  proof (cases "unstick_step C (K_lim C) \<Gamma> b")
    case None
    from stab_unstick[of C \<Gamma> b] show ?thesis
      by eventually_elim (simp add: None)
  next
    case (Some r)
    show ?thesis
    proof (cases r)
      case None
      from stab_unstick[of C \<Gamma> b] show ?thesis
        by eventually_elim (simp add: Some None)
    next
      case inner: (Some b')
      from stab_unstick[of C \<Gamma> b] stab_defeq[of C \<Gamma> a b'] show ?thesis
        by eventually_elim (simp add: Some inner)
    qed
  qed
  from left right both ul ur stab_structural[of C \<Gamma> a b] stab_spine_eq[of C \<Gamma> a b] show ?thesis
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

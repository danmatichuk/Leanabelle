theory CIC_Exec_Mono
  imports CIC_Exec_Lim
begin

text \<open>Every step is monotone in the functions it calls, so more fuel never changes a result.\<close>

section \<open>The orders\<close>

lemma le_opt_refl [simp]: "le_opt x x"
  by (simp add: le_opt_def)

lemma le_opt_None [simp]: "le_opt None y"
  by (simp add: le_opt_def)

lemma le_opt_SomeD: "le_opt x y \<Longrightarrow> x = Some r \<Longrightarrow> y = Some r"
  by (auto simp: le_opt_def)

lemma le_optI: "(\<And>r. x = Some r \<Longrightarrow> y = Some r) \<Longrightarrow> le_opt x y"
  by (cases x) (auto simp: le_opt_def)

lemma le_opt_trans: "le_opt x y \<Longrightarrow> le_opt y z \<Longrightarrow> le_opt x z"
  by (auto simp: le_opt_def)

lemma whnf_le_core: "whnf_le W W' \<Longrightarrow> w_core W e = Some r \<Longrightarrow> w_core W' e = Some r"
  unfolding whnf_le_def le_opt_def by (metis option.distinct(1))

lemma whnf_le_full: "whnf_le W W' \<Longrightarrow> w_full W e = Some r \<Longrightarrow> w_full W' e = Some r"
  unfolding whnf_le_def le_opt_def by (metis option.distinct(1))

lemma chk_le_infer: "chk_le K K' \<Longrightarrow> k_infer K \<Gamma> e = Some r \<Longrightarrow> k_infer K' \<Gamma> e = Some r"
  unfolding chk_le_def le_opt_def by (metis option.distinct(1))

lemma chk_le_isort: "chk_le K K' \<Longrightarrow> k_isort K \<Gamma> e = Some r \<Longrightarrow> k_isort K' \<Gamma> e = Some r"
  unfolding chk_le_def le_opt_def by (metis option.distinct(1))

lemma chk_le_defeq: "chk_le K K' \<Longrightarrow> k_defeq K \<Gamma> a b \<Longrightarrow> k_defeq K' \<Gamma> a b"
  by (auto simp: chk_le_def)

lemma chk_le_whnf: "chk_le K K' \<Longrightarrow> k_whnf K \<Gamma> e = Some r \<Longrightarrow> k_whnf K' \<Gamma> e = Some r"
  unfolding chk_le_def le_opt_def by (metis option.distinct(1))

lemma whnf_leI:
  "(\<And>e r. w_core W e = Some r \<Longrightarrow> w_core W' e = Some r) \<Longrightarrow>
   (\<And>e r. w_full W e = Some r \<Longrightarrow> w_full W' e = Some r) \<Longrightarrow> whnf_le W W'"
  by (auto simp: whnf_le_def intro: le_optI)

lemma chk_leI:
  "(\<And>\<Gamma> e r. k_infer K \<Gamma> e = Some r \<Longrightarrow> k_infer K' \<Gamma> e = Some r) \<Longrightarrow>
   (\<And>\<Gamma> e r. k_isort K \<Gamma> e = Some r \<Longrightarrow> k_isort K' \<Gamma> e = Some r) \<Longrightarrow>
   (\<And>\<Gamma> a b. k_defeq K \<Gamma> a b \<Longrightarrow> k_defeq K' \<Gamma> a b) \<Longrightarrow>
   (\<And>\<Gamma> e r. k_whnf K \<Gamma> e = Some r \<Longrightarrow> k_whnf K' \<Gamma> e = Some r) \<Longrightarrow> chk_le K K'"
  by (auto simp: chk_le_def intro: le_optI)

lemma whnf_le_refl [simp]: "whnf_le W W"
  by (simp add: whnf_le_def)

lemma whnf_le_trans: "whnf_le W W' \<Longrightarrow> whnf_le W' W'' \<Longrightarrow> whnf_le W W''"
  by (auto intro!: whnf_leI dest: whnf_le_core whnf_le_full)

lemma chk_le_refl [simp]: "chk_le K K"
  by (simp add: chk_le_def)

lemma chk_le_trans: "chk_le K K' \<Longrightarrow> chk_le K' K'' \<Longrightarrow> chk_le K K''"
  by (rule chk_leI) (blast dest: chk_le_infer chk_le_isort chk_le_defeq chk_le_whnf)+

section \<open>Normalisation\<close>

lemma case_not_lam:
  "\<not> (\<exists>A b. e = Lam A b) \<Longrightarrow> (case e of Lam A b \<Rightarrow> X A b | _ \<Rightarrow> Y) = Y"
  by (cases e) auto

text \<open>What \<open>iota_step\<close> does once the major premise is normalised; this does not depend on fuel.\<close>
definition iota_tail :: "cenv \<Rightarrow> name \<Rightarrow> level list \<Rightarrow> expr list \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr option" where
  "iota_tail C c us as m mj \<equiv>
     (let mj' = (case mj of Lit l \<Rightarrow> lit_unfold l | _ \<Rightarrow> mj) in
      (case strip_app mj' of 
        (Const k cus, cargs) \<Rightarrow> (case c_rule C (c, k) of
            Some (ps, n, lhs, rhs, ni, nc) \<Rightarrow>
              let vars = rev (take (m - ni) as @ drop nc cargs) 
                           @ drop (m - ni) (take m as) @ take nc cargs;
                  us' = us @ cus
              in if length us' = length ps \<and> length vars = n \<and>
                    inst_rule ps us' vars lhs = mkApps (Const c us) (as[m := mj'])
                 then Some (inst_rule ps us' vars rhs) else None
          | None \<Rightarrow> None)
      | _ \<Rightarrow> None))"

lemma iota_step_alt:
  "iota_step C nrm t = (case strip_app t of
      (Const c us, as) \<Rightarrow> (case c_strict C c of
          Some m \<Rightarrow> 
            if length as = Suc m then
              (case nrm (as ! m) of 
                None \<Rightarrow> None
              | Some mj \<Rightarrow> Some (iota_tail C c us as m mj))
            else Some None
        | None \<Rightarrow> Some None)
    | _ \<Rightarrow> Some None)"
  unfolding iota_step_def iota_tail_def ..

lemma iota_step_mono:
  assumes "\<And>e r. nrm e = Some r \<Longrightarrow> nrm' e = Some r"
    and "iota_step C nrm t = Some x"
  shows "iota_step C nrm' t = Some x"
  using assms(2) unfolding iota_step_alt
  by (auto split: prod.splits expr.splits option.splits if_splits dest!: assms(1))

lemma w_core_step_mono':
  assumes "whnf_le W W'" "w_core_step C W e = Some r"
  shows "w_core_step C W' e = Some r"
proof -
  note c = whnf_le_core[OF assms(1)] and f = whnf_le_full[OF assms(1)]
  have i: "\<And>t x. iota_step C (w_full W) t = Some x \<Longrightarrow> iota_step C (w_full W') t = Some x"
    by (rule iota_step_mono) (rule f)
  show ?thesis
  proof (cases e)
    case (App g a)
    with assms(2) obtain g' where g': "w_core W g = Some g'"
      by (auto simp: w_core_step_def split: option.splits)
    note g'' = c[OF g']
    show ?thesis
    proof (cases "\<exists>A b. g' = Lam A b")
      case True
      then obtain A b where [simp]: "g' = Lam A b" by blast
      from assms(2) App g' have "w_core W (inst0 b a) = Some r"
        by (simp add: w_core_step_def)
      from c[OF this] App g'' show ?thesis by (simp add: w_core_step_def)
    next
      case False
      have red: "w_core_step C V e = (case iota_step C (w_full V) (App g' a) of None \<Rightarrow> None 
                 | Some None \<Rightarrow> Some (App g' a) | Some (Some q) \<Rightarrow> w_core V q)" 
        if "w_core V g = Some g'" for V
        using that App False by (cases g'; clarsimp simp: w_core_step_def)
      from assms(2) red[OF g']
      have i0: "(case iota_step C (w_full W) (App g' a) of None \<Rightarrow> None 
                 | Some None \<Rightarrow> Some (App g' a) | Some (Some q) \<Rightarrow> w_core W q) = Some r"
        by simp
      then obtain x where x: "iota_step C (w_full W) (App g' a) = Some x"
        by (auto split: option.splits)
      note x' = i[OF x]
      show ?thesis
      proof (cases x)
        case None
        with i0 x x' red[OF g''] show ?thesis by simp
      next
        case (Some q)
        with i0 x have "w_core W q = Some r" by simp
        from c[OF this] Some x' red[OF g''] show ?thesis by simp
      qed
    qed
  next
    case (LetE A v b nd)
    with assms(2) have "w_core W (inst0 b v) = Some r" by (simp add: w_core_step_def)
    from c[OF this] LetE show ?thesis by (simp add: w_core_step_def)
  next
    case (Proj S j s)
    with assms(2) obtain s' where s': "w_full W s = Some s'"
      by (auto simp: w_core_step_def split: option.splits)
    note s'' = f[OF s']
    show ?thesis
    proof (cases "proj_step C S j s'")
      case None
      with assms(2) Proj s' s'' show ?thesis by (simp add: w_core_step_def)
    next
      case (Some q)
      with assms(2) Proj s' have "w_core W q = Some r" by (simp add: w_core_step_def)
      from c[OF this] Some Proj s'' show ?thesis by (simp add: w_core_step_def)
    qed
  qed (use assms(2) in \<open>auto simp: w_core_step_def\<close>)
qed

lemma w_core_step_mono:
  "whnf_le W W' \<Longrightarrow> le_opt (w_core_step C W e) (w_core_step C W' e)"
  by (rule le_optI) (rule w_core_step_mono')

lemma w_full_step_mono':
  assumes "whnf_le W W'" "w_full_step C W e = Some r"
  shows "w_full_step C W' e = Some r"
  using assms(2) unfolding w_full_step_def
  by (auto split: option.splits dest!: whnf_le_core[OF assms(1)] whnf_le_full[OF assms(1)])

lemma w_full_step_mono:
  "whnf_le W W' \<Longrightarrow> le_opt (w_full_step C W e) (w_full_step C W' e)"
  by (rule le_optI) (rule w_full_step_mono')

section \<open>Inference\<close>

lemma ensure_sort_mono':
  assumes "chk_le K K'" "ensure_sort K \<Gamma> \<tau> = Some u"
  shows "ensure_sort K' \<Gamma> \<tau> = Some u"
  using assms(2) unfolding ensure_sort_def
  by (auto split: expr.splits option.splits if_splits
      dest!: chk_le_whnf[OF assms(1)] chk_le_isort[OF assms(1)])

lemma ensure_sort_mono:
  "chk_le K K' \<Longrightarrow> le_opt (ensure_sort K \<Gamma> \<tau>) (ensure_sort K' \<Gamma> \<tau>)"
  by (rule le_optI) (rule ensure_sort_mono')

lemma ensure_pi_mono':
  assumes "chk_le K K'" "ensure_pi K \<Gamma> F = Some x"
  shows "ensure_pi K' \<Gamma> F = Some x"
proof (cases "\<exists>A B. F = ForallE A B")
  case True
  with assms(2) show ?thesis by (auto simp: ensure_pi_def)
next
  case False
  then have *: "ensure_pi K \<Gamma> F = (case k_isort K \<Gamma> F of None \<Rightarrow> None
      | Some l \<Rightarrow> (case k_whnf K \<Gamma> F of Some (ForallE A B) \<Rightarrow> Some (A, B) | _ \<Rightarrow> None))" for K
    by (cases F) (auto simp: ensure_pi_def)
  from assms(2) show ?thesis
    unfolding *
    by (auto split: option.splits expr.splits
        dest!: chk_le_whnf[OF assms(1)] chk_le_isort[OF assms(1)])
qed

lemma ensure_pi_mono:
  "chk_le K K' \<Longrightarrow> le_opt (ensure_pi K \<Gamma> F) (ensure_pi K' \<Gamma> F)"
  by (rule le_optI) (rule ensure_pi_mono')

lemma check_expr_mono:
  assumes "chk_le K K'" "check_expr K \<Gamma> e A"
  shows "check_expr K' \<Gamma> e A"
  using assms(2) unfolding check_expr_def
  by (auto split: option.splits
      dest!: chk_le_infer[OF assms(1)] chk_le_isort[OF assms(1)] chk_le_defeq[OF assms(1)])

text \<open>The part of \<open>infer_proj\<close> after the structure's type has been normalised.\<close>
definition proj_tail ::
  "chk_funs \<Rightarrow> lctx \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> name list \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr option"
  where
  "proj_tail K \<Gamma> S i s np nf ps cty T0 \<equiv> (case strip_app T0 of
      (Const c us, as) \<Rightarrow>
        if c = S \<and> length us = length ps \<and> length as = np \<and> i < nf then
          (case k_isort K \<Gamma> T0 of
            None \<Rightarrow> None
          | Some l \<Rightarrow>
              (case (case inst_foralls as (instLE ps us cty) of
                       Some T \<Rightarrow> proj_type S s 0 i T | None \<Rightarrow> None) of
                None \<Rightarrow> None
              | Some \<tau> \<Rightarrow>
                  if evalL (\<lambda>_. 1) l \<noteq> 0 then Some \<tau>
                  else (case k_isort K \<Gamma> \<tau> of
                    Some l' \<Rightarrow> if equivL_dec l' level.Zero then Some \<tau> else None
                  | None \<Rightarrow> None)))
        else None
    | _ \<Rightarrow> None)"

text \<open>The type of the projected term, as an application of the structure.\<close>
definition proj_struct_type :: "chk_funs \<Rightarrow> lctx \<Rightarrow> name \<Rightarrow> expr \<Rightarrow> expr option" where
  "proj_struct_type K \<Gamma> S T0' \<equiv> (if is_app_of S T0' then Some T0'
     else (case k_isort K \<Gamma> T0' of None \<Rightarrow> None | Some l \<Rightarrow> k_whnf K \<Gamma> T0'))"

lemma infer_proj_alt:
  "infer_proj C K \<Gamma> S i s = (case c_struct C S of
      None \<Rightarrow> None
    | Some (ctor, np, nf) \<Rightarrow> (case c_const C ctor of
        None \<Rightarrow> None
      | Some (ps, cty) \<Rightarrow> (case k_infer K \<Gamma> s of
          None \<Rightarrow> None
        | Some T0' \<Rightarrow> (case proj_struct_type K \<Gamma> S T0' of
            None \<Rightarrow> None
          | Some T0 \<Rightarrow> proj_tail K \<Gamma> S i s np nf ps cty T0))))"
  unfolding infer_proj_def proj_tail_def proj_struct_type_def ..

lemma proj_struct_type_mono:
  assumes "chk_le K K'" "proj_struct_type K \<Gamma> S T0' = Some T0"
  shows "proj_struct_type K' \<Gamma> S T0' = Some T0"
  using assms(2) unfolding proj_struct_type_def
  by (auto split: option.splits if_splits
      dest!: chk_le_whnf[OF assms(1)] chk_le_isort[OF assms(1)])

lemma proj_tail_mono:
  assumes "chk_le K K'" "proj_tail K \<Gamma> S i s np nf ps cty T0 = Some \<tau>"
  shows "proj_tail K' \<Gamma> S i s np nf ps cty T0 = Some \<tau>"
  using assms(2) unfolding proj_tail_def
  by (auto split: prod.splits expr.splits option.splits if_splits
      dest!: chk_le_isort[OF assms(1)])

lemma infer_proj_mono':
  assumes "chk_le K K'" "infer_proj C K \<Gamma> S i s = Some \<tau>"
  shows "infer_proj C K' \<Gamma> S i s = Some \<tau>"
  using assms(2) unfolding infer_proj_alt
  by (auto split: option.splits prod.splits
      dest!: chk_le_infer[OF assms(1)] proj_struct_type_mono[OF assms(1)]
        proj_tail_mono[OF assms(1)])

lemma infer_step_mono':
  assumes "whnf_le W W'" "chk_le K K'" "infer_step C W K \<Gamma> e = Some \<tau>"
  shows "infer_step C W' K' \<Gamma> e = Some \<tau>"
  using assms(3) unfolding infer_step_def Let_def
  by (auto split: expr.splits option.splits prod.splits if_splits literal.splits
      dest!: chk_le_infer[OF assms(2)] chk_le_isort[OF assms(2)]
        ensure_pi_mono'[OF assms(2)] check_expr_mono[OF assms(2)]
        infer_proj_mono'[OF assms(2)])

lemma infer_step_mono:
  "whnf_le W W' \<Longrightarrow> chk_le K K' \<Longrightarrow>
   le_opt (infer_step C W K \<Gamma> e) (infer_step C W' K' \<Gamma> e)"
  by (rule le_optI) (rule infer_step_mono')

lemma isort_step_mono':
  assumes "whnf_le W W'" "chk_le K K'" "isort_step C W K \<Gamma> T = Some u"
  shows "isort_step C W' K' \<Gamma> T = Some u"
  using assms(3) unfolding isort_step_def
  by (auto split: option.splits
      dest!: chk_le_infer[OF assms(2)] ensure_sort_mono'[OF assms(2)])

lemma isort_step_mono:
  "whnf_le W W' \<Longrightarrow> chk_le K K' \<Longrightarrow>
   le_opt (isort_step C W K \<Gamma> T) (isort_step C W' K' \<Gamma> T)"
  by (rule le_optI) (rule isort_step_mono')

section \<open>Definitional equality\<close>

lemma proof_irrel_mono:
  assumes "chk_le K K'" "proof_irrel K \<Gamma> a b"
  shows "proof_irrel K' \<Gamma> a b"
  using assms(2) unfolding proof_irrel_def
  by (auto split: option.splits
      dest!: chk_le_infer[OF assms(1)] chk_le_isort[OF assms(1)] chk_le_defeq[OF assms(1)])

lemma spine_eq_mono:
  assumes "chk_le K K'" "spine_eq K \<Gamma> a b"
  shows "spine_eq K' \<Gamma> a b"
  using assms(2) unfolding spine_eq_def
  by (auto split: prod.splits dest: chk_le_defeq[OF assms(1)]
      elim!: list_all2_mono)

lemma eta_eq_mono:
  assumes "chk_le K K'" "eta_eq K \<Gamma> e lam"
  shows "eta_eq K' \<Gamma> e lam"
  using assms(2) unfolding eta_eq_def
  by (auto split: option.splits prod.splits
      dest!: chk_le_infer[OF assms(1)] ensure_pi_mono'[OF assms(1)] chk_le_defeq[OF assms(1)])

text \<open>The part of \<open>eta_struct\<close> after the type has been normalised.\<close>
definition eta_struct_tail :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "eta_struct_tail C K \<Gamma> t s T \<equiv> (case strip_app T of
      (Const S us, as) \<Rightarrow> (case c_struct C S of
          Some (ctor, np, nf) \<Rightarrow>
            (let ex = mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf]) in
             length as = np \<and> check_expr K \<Gamma> ex T \<and>
             (if nf = 0 then check_expr K \<Gamma> s T
              else (case fst (strip_app s) of
                  Const k vs \<Rightarrow> k = ctor \<and> spine_eq K \<Gamma> ex s
                | _ \<Rightarrow> False)))
        | None \<Rightarrow> False)
    | _ \<Rightarrow> False)"

lemma eta_struct_alt:
  "eta_struct C K \<Gamma> t s = (case k_infer K \<Gamma> t of
      None \<Rightarrow> False
    | Some T' \<Rightarrow> (case k_isort K \<Gamma> T' of
        None \<Rightarrow> False
      | Some l \<Rightarrow> (case k_whnf K \<Gamma> T' of
          None \<Rightarrow> False
        | Some T \<Rightarrow> eta_struct_tail C K \<Gamma> t s T)))"
  unfolding eta_struct_def eta_struct_tail_def ..

lemma eta_struct_tail_mono:
  assumes "chk_le K K'" "eta_struct_tail C K \<Gamma> t s T"
  shows "eta_struct_tail C K' \<Gamma> t s T"
proof (cases "strip_app T")
  case (Pair h as)
  show ?thesis
  proof (cases h)
    case (Const S us)
    show ?thesis
    proof (cases "c_struct C S")
      case None
      with assms(2) Pair Const show ?thesis by (simp add: eta_struct_tail_def)
    next
      case (Some x)
      obtain ctor np nf where x: "x = (ctor, np, nf)" by (cases x)
      from assms(2) Pair Const Some x show ?thesis
        unfolding eta_struct_tail_def Let_def
        by (auto split: expr.splits if_splits
            dest!: check_expr_mono[OF assms(1)] spine_eq_mono[OF assms(1)])
    qed
  qed (use assms(2) Pair in \<open>auto simp: eta_struct_tail_def\<close>)
qed

lemma eta_struct_mono:
  assumes "chk_le K K'" "eta_struct C K \<Gamma> t s"
  shows "eta_struct C K' \<Gamma> t s"
  using assms(2) unfolding eta_struct_alt
  by (auto split: option.splits
      dest!: chk_le_infer[OF assms(1)] chk_le_isort[OF assms(1)] chk_le_whnf[OF assms(1)]
        eta_struct_tail_mono[OF assms(1)])

section \<open>The K-rule and stuck terms\<close>

lemma major_K_mono:
  assumes "chk_le K K'" "major_K C K \<Gamma> r mj = Some new"
  shows "major_K C K' \<Gamma> r mj = Some new"
  using assms(2) unfolding major_K_def Let_def
  by (auto split: option.splits prod.splits expr.splits if_splits
      dest!: chk_le_infer[OF assms(1)] chk_le_isort[OF assms(1)] chk_le_whnf[OF assms(1)]
        check_expr_mono[OF assms(1)])

lemma lit_eq_mono:
  assumes "chk_le K K'" "lit_eq K \<Gamma> l other"
  shows "lit_eq K' \<Gamma> l other"
  using assms(2) unfolding lit_eq_def
  by (auto split: expr.splits dest!: chk_le_defeq[OF assms(1)])

lemma binder_eq_mono:
  assumes "chk_le K K'" "binder_eq is_pi K \<Gamma> A t A' t'"
  shows "binder_eq is_pi K' \<Gamma> A t A' t'"
  using assms(2) unfolding binder_eq_def Let_def
  by (auto split: if_splits
      dest!: chk_le_infer[OF assms(1)] chk_le_isort[OF assms(1)] chk_le_defeq[OF assms(1)])

lemma same_shape_mono:
  assumes "chk_le K K'" "same_shape K \<Gamma> a b"
  shows "same_shape K' \<Gamma> a b"
  using assms(2) unfolding same_shape_def
  by (auto split: expr.splits
      dest!: binder_eq_mono[OF assms(1)] spine_eq_mono[OF assms(1)] chk_le_defeq[OF assms(1)])

lemma structural_mono:
  assumes "chk_le K K'" "structural C K \<Gamma> a b"
  shows "structural C K' \<Gamma> a b"
  using assms(2) unfolding structural_def
  by (auto split: expr.splits
      dest!: binder_eq_mono[OF assms(1)] eta_eq_mono[OF assms(1)] lit_eq_mono[OF assms(1)]
        same_shape_mono[OF assms(1)] eta_struct_mono[OF assms(1)])

text \<open>The part of \<open>unstick_step\<close> for a term that is not a projection.\<close>
definition unstick_app :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option option" where
  "unstick_app C K \<Gamma> e \<equiv> (case strip_app e of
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
    | _ \<Rightarrow> unstick_app C K \<Gamma> e)"
  unfolding unstick_step_def unstick_app_def by (simp split: expr.splits)

lemma unstick_app_mono:
  assumes "chk_le K K'" "unstick_app C K \<Gamma> e = Some x"
  shows "unstick_app C K' \<Gamma> e = Some x"
  using assms(2) unfolding unstick_app_def
  by (auto split: prod.splits expr.splits option.splits if_splits
      dest!: major_K_mono[OF assms(1)] chk_le_whnf[OF assms(1)])

lemma unstick_step_mono:
  assumes "chk_le K K'" "unstick_step C K \<Gamma> e = Some x"
  shows "unstick_step C K' \<Gamma> e = Some x"
  using assms(2) unfolding unstick_step_alt
  by (auto split: expr.splits option.splits if_splits
      dest!: unstick_app_mono[OF assms(1)] chk_le_whnf[OF assms(1)])

lemma lazy_delta_mono:
  assumes le: "chk_le K K'" and ld: "lazy_delta C K \<Gamma> a b"
  shows "lazy_delta C K' \<Gamma> a b"
proof -
  define L where "L K = (case unfold_def C a of Some a' \<Rightarrow> k_defeq K \<Gamma> a' b | None \<Rightarrow> False)" 
    for K :: chk_funs
  define R where "R K = (case unfold_def C b of Some b' \<Rightarrow> k_defeq K \<Gamma> a b' | None \<Rightarrow> False)" 
    for K :: chk_funs
  define B where "B K = (case unfold_def C a of 
      Some a' \<Rightarrow> (case unfold_def C b of Some b' \<Rightarrow> k_defeq K \<Gamma> a' b' | None \<Rightarrow> False)
    | None \<Rightarrow> False)" for K :: chk_funs
  define U1 where "U1 K = (case unstick_step C K \<Gamma> a of 
      Some (Some a') \<Rightarrow> k_defeq K \<Gamma> a' b | _ \<Rightarrow> False)" for K :: chk_funs
  define U2 where "U2 K = (case unstick_step C K \<Gamma> b of 
      Some (Some b') \<Rightarrow> k_defeq K \<Gamma> a b' | _ \<Rightarrow> False)" for K :: chk_funs
  have mono: "L K \<Longrightarrow> L K'" "R K \<Longrightarrow> R K'" "B K \<Longrightarrow> B K'" "U1 K \<Longrightarrow> U1 K'" "U2 K \<Longrightarrow> U2 K'"
    unfolding L_def R_def B_def U1_def U2_def
    by (auto split: option.splits dest!: chk_le_defeq[OF le] unstick_step_mono[OF le])
  have eq: "lazy_delta C K \<Gamma> a b = (a = b \<or> (case delta_height C a of
       None \<Rightarrow> (case delta_height C b of
           None \<Rightarrow> structural C K \<Gamma> a b \<or> U1 K \<or> U2 K
         | Some j \<Rightarrow> R K)
     | Some i \<Rightarrow> (case delta_height C b of
           None \<Rightarrow> L K
         | Some j \<Rightarrow> (fst (strip_app a) = fst (strip_app b) \<and> spine_eq K \<Gamma> a b) \<or> 
             (if j < i then L K else if i < j then R K else B K))))" for K :: chk_funs
    unfolding lazy_delta_def Let_def L_def R_def B_def U1_def U2_def ..
  from ld show ?thesis
    unfolding eq
    by (auto split: option.splits if_splits 
        dest: mono structural_mono[OF le] spine_eq_mono[OF le])
qed

lemma defeq_step_mono:
  assumes "whnf_le W W'" "chk_le K K'" "defeq_step C W K \<Gamma> a b"
  shows "defeq_step C W' K' \<Gamma> a b"
  using assms(3) unfolding defeq_step_def
  by (auto split: option.splits
      dest!: proof_irrel_mono[OF assms(2)] whnf_le_core[OF assms(1)]
        lazy_delta_mono[OF assms(2)])

lemma whnf_step_mono':
  assumes "whnf_le W W'" "chk_le K K'" "whnf_step C W K \<Gamma> e = Some r"
  shows "whnf_step C W' K' \<Gamma> e = Some r"
  using assms(3) unfolding whnf_step_def
  by (auto split: option.splits
      dest!: whnf_le_full[OF assms(1)] unstick_step_mono[OF assms(2)] chk_le_whnf[OF assms(2)])

section \<open>Fuel\<close>

lemma whnf_fuel_Suc_le: "whnf_le (whnf_fuel n C) (whnf_fuel (Suc n) C)"
proof (induction n)
  case 0
  show ?case by (simp add: whnf_le_def)
next
  case (Suc n)
  then show ?case
    by (auto simp: Let_def intro!: whnf_leI dest: w_core_step_mono' w_full_step_mono')
qed

theorem whnf_fuel_mono: "m \<le> n \<Longrightarrow> whnf_le (whnf_fuel m C) (whnf_fuel n C)"
proof (induction rule: dec_induct)
  case base
  show ?case by simp
next
  case (step k)
  then show ?case by (blast intro: whnf_le_trans whnf_fuel_Suc_le)
qed

lemma chk_fuel_Suc_sel:
  "k_infer (chk_fuel (Suc n) C W) \<Gamma> e = infer_step C W (chk_fuel n C W) \<Gamma> e"
  "k_isort (chk_fuel (Suc n) C W) \<Gamma> e = isort_step C W (chk_fuel n C W) \<Gamma> e"
  "k_defeq (chk_fuel (Suc n) C W) \<Gamma> a b = defeq_step C W (chk_fuel n C W) \<Gamma> a b"
  "k_whnf (chk_fuel (Suc n) C W) \<Gamma> e = whnf_step C W (chk_fuel n C W) \<Gamma> e"
  by (simp_all add: Let_def)

lemma chk_fuel_mono_W:
  assumes W: "whnf_le W W'"
  shows "chk_le (chk_fuel n C W) (chk_fuel n C W')"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case
  proof (rule chk_leI)
    fix \<Gamma> e r assume "k_infer (chk_fuel (Suc n) C W) \<Gamma> e = Some r"
    then have "infer_step C W (chk_fuel n C W) \<Gamma> e = Some r" by (simp only: chk_fuel_Suc_sel)
    from infer_step_mono'[OF W Suc this] show "k_infer (chk_fuel (Suc n) C W') \<Gamma> e = Some r"
      by (simp only: chk_fuel_Suc_sel)
  next
    fix \<Gamma> e r assume "k_isort (chk_fuel (Suc n) C W) \<Gamma> e = Some r"
    then have "isort_step C W (chk_fuel n C W) \<Gamma> e = Some r" by (simp only: chk_fuel_Suc_sel)
    from isort_step_mono'[OF W Suc this] show "k_isort (chk_fuel (Suc n) C W') \<Gamma> e = Some r"
      by (simp only: chk_fuel_Suc_sel)
  next
    fix \<Gamma> a b assume "k_defeq (chk_fuel (Suc n) C W) \<Gamma> a b"
    then have "defeq_step C W (chk_fuel n C W) \<Gamma> a b" by (simp only: chk_fuel_Suc_sel)
    from defeq_step_mono[OF W Suc this] show "k_defeq (chk_fuel (Suc n) C W') \<Gamma> a b"
      by (simp only: chk_fuel_Suc_sel)
  next
    fix \<Gamma> e r assume "k_whnf (chk_fuel (Suc n) C W) \<Gamma> e = Some r"
    then have "whnf_step C W (chk_fuel n C W) \<Gamma> e = Some r" by (simp only: chk_fuel_Suc_sel)
    from whnf_step_mono'[OF W Suc this] show "k_whnf (chk_fuel (Suc n) C W') \<Gamma> e = Some r"
      by (simp only: chk_fuel_Suc_sel)
  qed
qed

lemma chk_fuel_Suc_le: "chk_le (chk_fuel n C W) (chk_fuel (Suc n) C W)"
proof (induction n)
  case 0
  show ?case by (simp add: chk_le_def)
next
  case (Suc n)
  have W: "whnf_le W W" by simp
  show ?case
  proof (rule chk_leI)
    fix \<Gamma> e r assume "k_infer (chk_fuel (Suc n) C W) \<Gamma> e = Some r"
    then have "infer_step C W (chk_fuel n C W) \<Gamma> e = Some r" by (simp only: chk_fuel_Suc_sel)
    from infer_step_mono'[OF W Suc this]
    show "k_infer (chk_fuel (Suc (Suc n)) C W) \<Gamma> e = Some r"
      by (simp only: chk_fuel_Suc_sel)
  next
    fix \<Gamma> e r assume "k_isort (chk_fuel (Suc n) C W) \<Gamma> e = Some r"
    then have "isort_step C W (chk_fuel n C W) \<Gamma> e = Some r" by (simp only: chk_fuel_Suc_sel)
    from isort_step_mono'[OF W Suc this]
    show "k_isort (chk_fuel (Suc (Suc n)) C W) \<Gamma> e = Some r"
      by (simp only: chk_fuel_Suc_sel)
  next
    fix \<Gamma> a b assume "k_defeq (chk_fuel (Suc n) C W) \<Gamma> a b"
    then have "defeq_step C W (chk_fuel n C W) \<Gamma> a b" by (simp only: chk_fuel_Suc_sel)
    from defeq_step_mono[OF W Suc this]
    show "k_defeq (chk_fuel (Suc (Suc n)) C W) \<Gamma> a b"
      by (simp only: chk_fuel_Suc_sel)
  next
    fix \<Gamma> e r assume "k_whnf (chk_fuel (Suc n) C W) \<Gamma> e = Some r"
    then have "whnf_step C W (chk_fuel n C W) \<Gamma> e = Some r" by (simp only: chk_fuel_Suc_sel)
    from whnf_step_mono'[OF W Suc this]
    show "k_whnf (chk_fuel (Suc (Suc n)) C W) \<Gamma> e = Some r"
      by (simp only: chk_fuel_Suc_sel)
  qed
qed

lemma chk_fuel_mono_n: "m \<le> n \<Longrightarrow> chk_le (chk_fuel m C W) (chk_fuel n C W)"
proof (induction rule: dec_induct)
  case base
  show ?case by simp
next
  case (step k)
  then show ?case by (blast intro: chk_le_trans chk_fuel_Suc_le)
qed

lemma chk_fuel_mono:
  "m \<le> n \<Longrightarrow> whnf_le W W' \<Longrightarrow> chk_le (chk_fuel m C W) (chk_fuel n C W')"
  by (rule chk_le_trans[OF chk_fuel_mono_n chk_fuel_mono_W])

theorem checker_mono: "m \<le> n \<Longrightarrow> chk_le (checker C m) (checker C n)"
  unfolding checker_def by (rule chk_fuel_mono) (auto intro: whnf_fuel_mono)

text \<open>The functions for fuel \<open>n + 1\<close> in terms of those for fuel \<open>n\<close>.\<close>

lemma w_core_at_level: "w_core (whnf_fuel (Suc n) C) e = w_core_step C (whnf_fuel n C) e"
  by (simp add: Let_def)

lemma w_full_at_level: "w_full (whnf_fuel (Suc n) C) e = w_full_step C (whnf_fuel n C) e"
  by (simp add: Let_def)

lemma checker_le_inner: "chk_le (checker C n) (chk_fuel n C (whnf_fuel (Suc n) C))"
  unfolding checker_def by (rule chk_fuel_mono_W) (rule whnf_fuel_Suc_le)

lemma infer_at_level:
  "le_opt (infer_step C (whnf_fuel n C) (checker C n) \<Gamma> e) (k_infer (checker C (Suc n)) \<Gamma> e)"
proof (rule le_optI)
  fix r assume "infer_step C (whnf_fuel n C) (checker C n) \<Gamma> e = Some r"
  from infer_step_mono'[OF whnf_fuel_Suc_le checker_le_inner this]
  show "k_infer (checker C (Suc n)) \<Gamma> e = Some r"
    by (simp only: checker_def chk_fuel_Suc_sel)
qed

lemma isort_at_level:
  "le_opt (isort_step C (whnf_fuel n C) (checker C n) \<Gamma> T) (k_isort (checker C (Suc n)) \<Gamma> T)"
proof (rule le_optI)
  fix r assume "isort_step C (whnf_fuel n C) (checker C n) \<Gamma> T = Some r"
  from isort_step_mono'[OF whnf_fuel_Suc_le checker_le_inner this]
  show "k_isort (checker C (Suc n)) \<Gamma> T = Some r"
    by (simp only: checker_def chk_fuel_Suc_sel)
qed

lemma defeq_at_level:
  assumes "defeq_step C (whnf_fuel n C) (checker C n) \<Gamma> a b"
  shows "k_defeq (checker C (Suc n)) \<Gamma> a b"
  using defeq_step_mono[OF whnf_fuel_Suc_le checker_le_inner assms]
  by (simp only: checker_def chk_fuel_Suc_sel)

section \<open>The functions without fuel\<close>

lemma lim_iff:
  assumes uniq: "\<And>n m r r'. f n = Some r \<Longrightarrow> f m = Some r' \<Longrightarrow> r = r'"
  shows "(if \<exists>n r. f n = Some r then Some (SOME r. \<exists>n. f n = Some r) else None) = Some r
         \<longleftrightarrow> (\<exists>n. f n = Some r)"
proof
  assume L: "(if \<exists>n r. f n = Some r then Some (SOME r. \<exists>n. f n = Some r) else None) = Some r"
  then have ex: "\<exists>n r. f n = Some r" and r: "r = (SOME r. \<exists>n. f n = Some r)"
    by (auto split: if_splits)
  from ex obtain n r0 where "f n = Some r0" by blast
  then have "\<exists>n. f n = Some r0" by blast
  then have "\<exists>n. f n = Some (SOME r. \<exists>n. f n = Some r)"
    by (rule someI[where P = "\<lambda>r. \<exists>n. f n = Some r"])
  with r show "\<exists>n. f n = Some r" by simp
next
  assume "\<exists>n. f n = Some r"
  then obtain n where n: "f n = Some r" by blast
  have "(SOME r. \<exists>n. f n = Some r) = r"
  proof (rule some_equality)
    show "\<exists>n. f n = Some r" using n by blast
  next
    fix r' assume "\<exists>n. f n = Some r'"
    then show "r' = r" using n uniq by blast
  qed
  with n show "(if \<exists>n r. f n = Some r then Some (SOME r. \<exists>n. f n = Some r) else None) = Some r"
    by auto
qed

lemma w_core_fuel_unique:
  assumes "w_core (whnf_fuel n C) e = Some r" "w_core (whnf_fuel m C) e = Some r'"
  shows "r = r'"
  using whnf_le_core[OF whnf_fuel_mono[of n "max n m" C] assms(1)]
    whnf_le_core[OF whnf_fuel_mono[of m "max n m" C] assms(2)] by simp

lemma w_full_fuel_unique:
  assumes "w_full (whnf_fuel n C) e = Some r" "w_full (whnf_fuel m C) e = Some r'"
  shows "r = r'"
  using whnf_le_full[OF whnf_fuel_mono[of n "max n m" C] assms(1)]
    whnf_le_full[OF whnf_fuel_mono[of m "max n m" C] assms(2)] by simp

lemma k_infer_fuel_unique:
  assumes "k_infer (checker C n) \<Gamma> e = Some r" "k_infer (checker C m) \<Gamma> e = Some r'"
  shows "r = r'"
  using chk_le_infer[OF checker_mono[of n "max n m" C] assms(1)]
    chk_le_infer[OF checker_mono[of m "max n m" C] assms(2)] by simp

lemma k_isort_fuel_unique:
  assumes "k_isort (checker C n) \<Gamma> e = Some r" "k_isort (checker C m) \<Gamma> e = Some r'"
  shows "r = r'"
  using chk_le_isort[OF checker_mono[of n "max n m" C] assms(1)]
    chk_le_isort[OF checker_mono[of m "max n m" C] assms(2)] by simp

lemma k_whnf_fuel_unique:
  assumes "k_whnf (checker C n) \<Gamma> e = Some r" "k_whnf (checker C m) \<Gamma> e = Some r'"
  shows "r = r'"
  using chk_le_whnf[OF checker_mono[of n "max n m" C] assms(1)]
    chk_le_whnf[OF checker_mono[of m "max n m" C] assms(2)] by simp

lemma k_whnf_lim_iff: 
  "k_whnf_lim C \<Gamma> e = Some r \<longleftrightarrow> (\<exists>n. k_whnf (checker C n) \<Gamma> e = Some r)"
  unfolding k_whnf_lim_def
  by (rule lim_iff[of "\<lambda>n. k_whnf (checker C n) \<Gamma> e"]) (rule k_whnf_fuel_unique)

lemma w_core_lim_iff: "w_core_lim C e = Some r \<longleftrightarrow> (\<exists>n. w_core (whnf_fuel n C) e = Some r)"
  unfolding w_core_lim_def
  by (rule lim_iff[of "\<lambda>n. w_core (whnf_fuel n C) e"]) (rule w_core_fuel_unique)

lemma w_full_lim_iff: "w_full_lim C e = Some r \<longleftrightarrow> (\<exists>n. w_full (whnf_fuel n C) e = Some r)"
  unfolding w_full_lim_def
  by (rule lim_iff[of "\<lambda>n. w_full (whnf_fuel n C) e"]) (rule w_full_fuel_unique)

lemma k_infer_lim_iff:
  "k_infer_lim C \<Gamma> e = Some r \<longleftrightarrow> (\<exists>n. k_infer (checker C n) \<Gamma> e = Some r)"
  unfolding k_infer_lim_def
  by (rule lim_iff[of "\<lambda>n. k_infer (checker C n) \<Gamma> e"]) (rule k_infer_fuel_unique)

lemma k_isort_lim_iff:
  "k_isort_lim C \<Gamma> e = Some r \<longleftrightarrow> (\<exists>n. k_isort (checker C n) \<Gamma> e = Some r)"
  unfolding k_isort_lim_def
  by (rule lim_iff[of "\<lambda>n. k_isort (checker C n) \<Gamma> e"]) (rule k_isort_fuel_unique)

lemma whnf_le_lim: "whnf_le (whnf_fuel n C) (W_lim C)"
  by (rule whnf_leI) (auto simp: W_lim_def w_core_lim_iff w_full_lim_iff)

lemma chk_le_lim: "chk_le (checker C n) (K_lim C)"
  by (rule chk_leI) 
     (auto simp: K_lim_def k_infer_lim_iff k_isort_lim_iff k_defeq_lim_def k_whnf_lim_iff)

text \<open>The functions called by the step for fuel \<open>n + 1\<close> are below the fuel-free ones.\<close>
lemma inner_le_lim: "chk_le (chk_fuel n C (whnf_fuel (Suc n) C)) (K_lim C)"
proof -
  have "chk_le (chk_fuel n C (whnf_fuel (Suc n) C)) (checker C (Suc n))"
    unfolding checker_def by (rule chk_fuel_Suc_le)
  then show ?thesis by (rule chk_le_trans) (rule chk_le_lim)
qed

section \<open>The normalisation that uses typing\<close>

lemma whnf_step_mono:
  "whnf_le W W' \<Longrightarrow> chk_le K K' \<Longrightarrow> 
   le_opt (whnf_step C W K \<Gamma> e) (whnf_step C W' K' \<Gamma> e)"
  by (rule le_optI) (rule whnf_step_mono')

lemma whnf_at_level:
  "le_opt (whnf_step C (whnf_fuel n C) (checker C n) \<Gamma> e) (k_whnf (checker C (Suc n)) \<Gamma> e)"
proof (rule le_optI)
  fix r assume "whnf_step C (whnf_fuel n C) (checker C n) \<Gamma> e = Some r"
  from whnf_step_mono'[OF whnf_fuel_Suc_le checker_le_inner this]
  show "k_whnf (checker C (Suc n)) \<Gamma> e = Some r"
    by (simp only: checker_def chk_fuel_Suc_sel)
qed

end

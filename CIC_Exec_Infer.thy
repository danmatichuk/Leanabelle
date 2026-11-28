theory CIC_Exec_Infer
  imports CIC_Exec_Whnf
begin

text \<open>Soundness of one step of type inference, given sound functions for less fuel.\<close>

section \<open>Fresh variables\<close>

lemma fvars_le_max_fvar: "x \<in> fvars e \<Longrightarrow> x \<le> max_fvar e"
  by (induction e) (auto simp: le_max_iff_disj)

lemma fold_max_ge_init: "a \<le> fold max xs (a::nat)"
proof (induction xs arbitrary: a)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "a \<le> max x a" by simp
  also have "\<dots> \<le> fold max xs (max x a)" by (rule Cons.IH)
  finally show ?case by simp
qed

lemma fold_max_mem: "x \<in> set xs \<Longrightarrow> x \<le> fold max xs (a::nat)"
proof (induction xs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases "x = y")
    case True
    have "x \<le> max y a" using True by simp
    also have "\<dots> \<le> fold max ys (max y a)" by (rule fold_max_ge_init)
    finally show ?thesis by simp
  next
    case False
    with Cons.prems have "x \<in> set ys" by simp
    from Cons.IH[OF this] show ?thesis by simp
  qed
qed

lemma fresh_ctx: "map_of \<Gamma> (fresh \<Gamma> es) = None"
proof -
  have "y < fresh \<Gamma> es" if "y \<in> fst ` set \<Gamma>" for y
  proof -
    from that have "y \<in> set (map fst \<Gamma>)" by simp
    from fold_max_mem[OF this, of 0] show ?thesis
      by (simp add: fresh_def less_Suc_eq_le le_max_iff_disj)
  qed
  then have "fresh \<Gamma> es \<notin> fst ` set \<Gamma>" by blast
  then show ?thesis by (simp add: map_of_eq_None_iff)
qed

lemma fresh_fvars: "e \<in> set es \<Longrightarrow> fresh \<Gamma> es \<notin> fvars e"
proof
  assume e: "e \<in> set es" and x: "fresh \<Gamma> es \<in> fvars e"
  from e have "max_fvar e \<in> set (map max_fvar es)" by simp
  from fold_max_mem[OF this, of 0] fvars_le_max_fvar[OF x]
  have "fresh \<Gamma> es \<le> fold max (map max_fvar es) 0" by simp
  then show False by (simp add: fresh_def)
qed

lemma map_of_ctx_cons: "map_of ((x, A) # \<Gamma>) = (map_of \<Gamma>)(x \<mapsto> A)"
  by simp

section \<open>Components of soundness\<close>

lemma chk_sound_infer:
  "chk_sound E K \<Longrightarrow> k_infer K \<Gamma> e = Some \<tau> \<Longrightarrow> E;map_of \<Gamma> \<turnstile> e : \<tau>"
  by (simp add: chk_sound_def)

lemma chk_sound_isort:
  "chk_sound E K \<Longrightarrow> k_isort K \<Gamma> T = Some u \<Longrightarrow> E;map_of \<Gamma> \<turnstile> T : Sort u"
  by (simp add: chk_sound_def)

lemma chk_sound_defeq:
  "chk_sound E K \<Longrightarrow> k_defeq K \<Gamma> a b \<Longrightarrow> E;map_of \<Gamma> \<turnstile> a : \<tau>a \<Longrightarrow> E;map_of \<Gamma> \<turnstile> b : \<tau>b \<Longrightarrow>
   E;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a"
  unfolding chk_sound_def by blast

lemma chk_sound_whnf:
  "chk_sound E K \<Longrightarrow> k_whnf K \<Gamma> e = Some e' \<Longrightarrow> E;map_of \<Gamma> \<turnstile> e : \<tau> \<Longrightarrow>
   E;map_of \<Gamma> \<turnstile> e \<equiv> e' : \<tau>"
  unfolding chk_sound_def by blast

lemma whnf_sound_full: "whnf_sound E W \<Longrightarrow> w_full W e = Some e' \<Longrightarrow> steps E e e'"
  by (simp add: whnf_sound_def)

lemma whnf_sound_core: "whnf_sound E W \<Longrightarrow> w_core W e = Some e' \<Longrightarrow> steps E e e'"
  by (simp add: whnf_sound_def)

section \<open>Types as sorts and function types\<close>

lemma ensure_sort_sound:
  "well_behaved E \<Longrightarrow> chk_sound E K \<Longrightarrow> ensure_sort K \<Gamma> \<tau> = Some u \<Longrightarrow>
   E;map_of \<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> E;map_of \<Gamma> \<turnstile> e : Sort u"
proof -
  assume wb: "well_behaved E" and K: "chk_sound E K"
    and ens: "ensure_sort K \<Gamma> \<tau> = Some u" and ty: "E;map_of \<Gamma> \<turnstile> e : \<tau>"
  show ?thesis
  proof (cases "\<exists>u'. \<tau> = Sort u'")
    case True
    with ens ty show ?thesis by (auto simp: ensure_sort_def)
  next
    case False
    with ens obtain v where s: "k_isort K \<Gamma> \<tau> = Some v" and w: "k_whnf K \<Gamma> \<tau> = Some (Sort u)"
      by (auto simp: ensure_sort_def split: expr.splits option.splits)
    from chk_sound_whnf[OF K w chk_sound_isort[OF K s]]
    have "E;map_of \<Gamma> \<turnstile> \<tau> \<equiv> Sort u : Sort v" .
    from typed_defeq.conv[OF ty this] show ?thesis .
  qed
qed

lemma ensure_pi_sound:
  "well_behaved E \<Longrightarrow> chk_sound E K \<Longrightarrow> ensure_pi K \<Gamma> F = Some (A, B) \<Longrightarrow>
   E;map_of \<Gamma> \<turnstile> f : F \<Longrightarrow> E;map_of \<Gamma> \<turnstile> f : ForallE A B"
proof -
  assume wb: "well_behaved E" and K: "chk_sound E K"
    and ens: "ensure_pi K \<Gamma> F = Some (A, B)" and ty: "E;map_of \<Gamma> \<turnstile> f : F"
  show ?thesis
  proof (cases "\<exists>A' B'. F = ForallE A' B'")
    case True
    with ens ty show ?thesis by (auto simp: ensure_pi_def)
  next
    case False
    with ens obtain v where s: "k_isort K \<Gamma> F = Some v"
      and w: "k_whnf K \<Gamma> F = Some (ForallE A B)"
      by (auto simp: ensure_pi_def split: expr.splits option.splits)
    from chk_sound_whnf[OF K w chk_sound_isort[OF K s]]
    have "E;map_of \<Gamma> \<turnstile> F \<equiv> ForallE A B : Sort v" .
    from typed_defeq.conv[OF ty this] show ?thesis .
  qed
qed

lemma check_expr_sound:
  "well_behaved E \<Longrightarrow> chk_sound E K \<Longrightarrow> check_expr K \<Gamma> e A \<Longrightarrow> E;map_of \<Gamma> \<turnstile> e : A"
proof -
  assume wb: "well_behaved E" and K: "chk_sound E K" and chk: "check_expr K \<Gamma> e A"
  from chk obtain A' where inf: "k_infer K \<Gamma> e = Some A'"
    and alt: "A' = A \<or> (k_isort K \<Gamma> A' \<noteq> None \<and> k_infer K \<Gamma> A \<noteq> None \<and> k_defeq K \<Gamma> A' A)"
    by (auto simp: check_expr_def split: option.splits)
  from chk_sound_infer[OF K inf] have ty: "E;map_of \<Gamma> \<turnstile> e : A'" .
  from alt show ?thesis
  proof
    assume "A' = A"
    with ty show ?thesis by simp
  next
    assume "k_isort K \<Gamma> A' \<noteq> None \<and> k_infer K \<Gamma> A \<noteq> None \<and> k_defeq K \<Gamma> A' A"
    then obtain u T where s: "k_isort K \<Gamma> A' = Some u" and i: "k_infer K \<Gamma> A = Some T"
      and d: "k_defeq K \<Gamma> A' A"
      by auto
    from chk_sound_defeq[OF K d chk_sound_isort[OF K s] chk_sound_infer[OF K i]]
    have "E;map_of \<Gamma> \<turnstile> A' \<equiv> A : Sort u" .
    from T_conv_any[OF wb ty chk_sound_isort[OF K s] this] show ?thesis .
  qed
qed

section \<open>Projections\<close>

lemma infer_proj_sound:
  "well_behaved (env_of C) \<Longrightarrow> chk_sound (env_of C) K \<Longrightarrow>
   infer_proj C K \<Gamma> S i s = Some \<tau> \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> Proj S i s : \<tau>"
proof -
  let ?E = "env_of C"
  assume wb: "well_behaved ?E" and K: "chk_sound ?E K"
    and h: "infer_proj C K \<Gamma> S i s = Some \<tau>"
  from h obtain ctor np nf where cs: "c_struct C S = Some (ctor, np, nf)"
    by (auto simp: infer_proj_def split: option.splits)
  from h cs obtain ps cty where cc: "c_const C ctor = Some (ps, cty)"
    by (auto simp: infer_proj_def split: option.splits)
  from h cs cc obtain T0' where i1: "k_infer K \<Gamma> s = Some T0'"
    by (auto simp: infer_proj_def split: option.splits)
  from h cs cc i1 obtain T0 where w:
    "(if is_app_of S T0' then Some T0'
      else (case k_isort K \<Gamma> T0' of None \<Rightarrow> None | Some l \<Rightarrow> k_whnf K \<Gamma> T0')) = Some T0"
    by (auto simp: infer_proj_def split: option.splits)
  from w have chg: "T0 = T0' \<or> (\<exists>v. k_isort K \<Gamma> T0' = Some v \<and> k_whnf K \<Gamma> T0' = Some T0)"
    by (auto split: if_splits option.splits)
  from h cs cc i1 w have h2:
    "(case strip_app T0 of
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
      | _ \<Rightarrow> None) = Some \<tau>"
    by (simp add: infer_proj_def)
  obtain hd as where sa: "strip_app T0 = (hd, as)" by (cases "strip_app T0")
  from h2 sa obtain us where hd: "hd = Const S us"
    and len: "length us = length ps" "length as = np" "i < nf"
    by (auto split: expr.splits if_splits)
  from h2 sa hd len obtain l where isT0: "k_isort K \<Gamma> T0 = Some l"
    by (auto split: option.splits)
  from h2 sa hd len isT0 have ft:
    "(case inst_foralls as (instLE ps us cty) of
        Some T \<Rightarrow> proj_type S s 0 i T | None \<Rightarrow> None) = Some \<tau>"
    by (auto split: option.splits if_splits)
  from h2 sa hd len isT0 ft have fin:
    "evalL (\<lambda>_. 1) l \<noteq> 0 \<or> (\<exists>l'. k_isort K \<Gamma> \<tau> = Some l' \<and> equivL_dec l' level.Zero)"
    by (auto split: option.splits if_splits)

  have structs: "structs ?E S = Some (ctor, np, nf)" using cs by (simp add: env_of_def)
  have cst: "constants ?E ctor = Some (ps, cty)" using cc by (simp add: env_of_def)
  have ty0': "?E;map_of \<Gamma> \<turnstile> s : T0'" by (rule chk_sound_infer[OF K i1])
  have ty0: "?E;map_of \<Gamma> \<turnstile> s : T0"
    using chg
  proof
    assume "T0 = T0'"
    with ty0' show ?thesis by simp
  next
    assume "\<exists>v. k_isort K \<Gamma> T0' = Some v \<and> k_whnf K \<Gamma> T0' = Some T0"
    then obtain v where s: "k_isort K \<Gamma> T0' = Some v" and n: "k_whnf K \<Gamma> T0' = Some T0"
      by auto
    from chk_sound_whnf[OF K n chk_sound_isort[OF K s]]
    have "?E;map_of \<Gamma> \<turnstile> T0' \<equiv> T0 : Sort v" .
    from typed_defeq.conv[OF ty0' this] show ?thesis .
  qed
  have T0: "mkApps (Const S us) as = T0"
    using strip_app_mkApps[OF sa] hd by simp
  have sortT0: "?E;map_of \<Gamma> \<turnstile> T0 : Sort l" by (rule chk_sound_isort[OF K isT0])
  from fin show ?thesis
  proof
    assume "evalL (\<lambda>_. 1) l \<noteq> 0"
    from T_proj_data[OF structs cst ty0 sortT0 T0 this len ft] show ?thesis .
  next
    assume "\<exists>l'. k_isort K \<Gamma> \<tau> = Some l' \<and> equivL_dec l' level.Zero"
    then obtain l' where s: "k_isort K \<Gamma> \<tau> = Some l'" and z: "equivL_dec l' level.Zero" by auto
    from T_sort_conv[OF chk_sound_isort[OF K s] equivL_dec_sound[OF z]]
    have "?E;map_of \<Gamma> \<turnstile> \<tau> : Sort level.Zero" .
    from T_proj_prop[OF structs cst ty0 sortT0 this T0 len ft] show ?thesis .
  qed
qed

section \<open>Inference\<close>

lemma infer_step_sound:
  "well_behaved (env_of C) \<Longrightarrow> whnf_sound (env_of C) W \<Longrightarrow> chk_sound (env_of C) K \<Longrightarrow>
   infer_step C W K \<Gamma> e = Some \<tau> \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> e : \<tau>"
proof -
  let ?E = "env_of C"
  assume wb: "well_behaved ?E" and W: "whnf_sound ?E W" and K: "chk_sound ?E K"
    and h: "infer_step C W K \<Gamma> e = Some \<tau>"
  show ?thesis
  proof (cases e)
    case (BVar i)
    with h show ?thesis by (simp add: infer_step_def)
  next
    case (FVar x)
    with h have "map_of \<Gamma> x = Some \<tau>" by (simp add: infer_step_def)
    with FVar show ?thesis by (simp add: T_fvar)
  next
    case (Sort u)
    with h have "\<tau> = Sort (level.Succ u)" by (simp add: infer_step_def)
    with Sort show ?thesis by (simp add: T_sort)
  next
    case (Const c us)
    with h obtain ps ty where cc: "c_const C c = Some (ps, ty)"
      and len: "length us = length ps" and t: "instLE ps us ty = \<tau>"
      by (auto simp: infer_step_def split: option.splits if_splits)
    from cc have "constants ?E c = Some (ps, ty)" by (simp add: env_of_def)
    from T_const[OF this len t] Const show ?thesis by simp
  next
    case (App f a)
    with h obtain F where i: "k_infer K \<Gamma> f = Some F"
      by (auto simp: infer_step_def split: option.splits)
    from h App i obtain A B where ep: "ensure_pi K \<Gamma> F = Some (A, B)"
      and ck: "check_expr K \<Gamma> a A" and t: "inst0 B a = \<tau>"
      by (auto simp: infer_step_def split: option.splits if_splits)
    from T_app[OF ensure_pi_sound[OF wb K ep chk_sound_infer[OF K i]]
        check_expr_sound[OF wb K ck] t] App
    show ?thesis by simp
  next
    case (Lam A b)
    define x where "x = fresh \<Gamma> [b]"
    from h Lam obtain u where s: "k_isort K \<Gamma> A = Some u"
      by (auto simp: infer_step_def split: option.splits)
    from h Lam s obtain \<tau>' where i: "k_infer K ((x, A) # \<Gamma>) (inst0 b (FVar x)) = Some \<tau>'"
      and t: "\<tau> = ForallE A (abs0 x \<tau>')"
      by (auto simp: infer_step_def Let_def x_def split: option.splits)
    from chk_sound_infer[OF K i]
    have body: "?E;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 b (FVar x) : \<tau>'" by simp
    have fr: "map_of \<Gamma> x = None" unfolding x_def by (rule fresh_ctx)
    have nf: "x \<notin> fvars b" unfolding x_def by (rule fresh_fvars) simp
    from T_lam[OF chk_sound_isort[OF K s] body refl fr nf refl] Lam t show ?thesis by simp
  next
    case (ForallE A b)
    define x where "x = fresh \<Gamma> [b]"
    from h ForallE obtain u where s: "k_isort K \<Gamma> A = Some u"
      by (auto simp: infer_step_def split: option.splits)
    from h ForallE s obtain v where i: "k_isort K ((x, A) # \<Gamma>) (inst0 b (FVar x)) = Some v"
      and t: "\<tau> = Sort (level.IMax u v)"
      by (auto simp: infer_step_def Let_def x_def split: option.splits)
    from chk_sound_isort[OF K i]
    have body: "?E;(map_of \<Gamma>)(x \<mapsto> A) \<turnstile> inst0 b (FVar x) : Sort v" by simp
    have fr: "map_of \<Gamma> x = None" unfolding x_def by (rule fresh_ctx)
    have nf: "x \<notin> fvars b" unfolding x_def by (rule fresh_fvars) simp
    from T_forall[OF chk_sound_isort[OF K s] body refl fr nf] ForallE t show ?thesis by simp
  next
    case (LetE A v b nd)
    with h obtain u where s: "k_isort K \<Gamma> A = Some u"
      by (auto simp: infer_step_def split: option.splits)
    from h LetE s have ck: "check_expr K \<Gamma> v A" and i: "k_infer K \<Gamma> (inst0 b v) = Some \<tau>"
      by (auto simp: infer_step_def split: if_splits)
    from T_let[OF chk_sound_isort[OF K s] check_expr_sound[OF wb K ck]
        chk_sound_infer[OF K i] refl] LetE
    show ?thesis by simp
  next
    case (Lit l)
    with h show ?thesis
      by (cases l) (auto simp: infer_step_def T_lit_nat T_lit_str)
  next
    case (Proj S i s)
    with h have "infer_proj C K \<Gamma> S i s = Some \<tau>" by (simp add: infer_step_def)
    from infer_proj_sound[OF wb K this] Proj show ?thesis by simp
  qed
qed

lemma isort_step_sound:
  "well_behaved (env_of C) \<Longrightarrow> whnf_sound (env_of C) W \<Longrightarrow> chk_sound (env_of C) K \<Longrightarrow>
   isort_step C W K \<Gamma> T = Some u \<Longrightarrow> env_of C;map_of \<Gamma> \<turnstile> T : Sort u"
proof -
  let ?E = "env_of C"
  assume wb: "well_behaved ?E" and W: "whnf_sound ?E W" and K: "chk_sound ?E K"
    and h: "isort_step C W K \<Gamma> T = Some u"
  from h obtain \<tau> where i: "k_infer K \<Gamma> T = Some \<tau>" and e: "ensure_sort K \<Gamma> \<tau> = Some u"
    by (auto simp: isort_step_def split: option.splits)
  from ensure_sort_sound[OF wb K e chk_sound_infer[OF K i]] show ?thesis .
qed

end

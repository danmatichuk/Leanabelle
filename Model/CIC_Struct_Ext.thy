theory CIC_Struct_Ext
  imports CIC_Model_Ext
begin

text \<open>
  Adding a structure to an environment and its model. The structure is given by the types of
  its type constant and of its constructor. What is checked: the names are new, the types have
  the expected shape, and the types of the fields live in the sort of the structure, which is
  not \<open>Prop\<close>.
\<close>

section \<open>Auxiliary facts\<close>

lemma arity_instB_FVar [simp]: "arity (instB [FVar x] k e) = arity e"
  by (induction e arbitrary: k) (auto simp: instB_def)

lemma fvars_skip: "fvars (skip e n) \<subseteq> fvars e"
proof (induction n arbitrary: e)
  case (Suc n)
  then show ?case by (cases e) auto
qed simp

lemma agree_fresh: "x \<notin> fvars A \<Longrightarrow> agree M \<sigma> (\<rho>(x := v)) M \<sigma> \<rho> A"
  unfolding agree_def by (auto intro!: interp_fvars)

lemma tele_fresh: "x \<notin> fvars e \<Longrightarrow> tele_all (\<lambda>A. x \<notin> fvars A) e n"
proof (induction n arbitrary: e)
  case (Suc n)
  then show ?case by (cases e) auto
qed simp

lemma structE_fresh:
  assumes "x \<notin> fvars e"
  shows "structE M \<sigma> (\<rho>(x := v)) e stk n = structE M \<sigma> \<rho> e stk n"
  by (rule structE_cong, rule tele_all_mono[OF tele_fresh[OF assms]], rule agree_fresh)

lemma rspine_fresh:
  assumes "x \<notin> fvars e"
  shows "rspine M \<sigma> (\<rho>(x := v)) e stk vs = rspine M \<sigma> \<rho> e stk vs"
  by (rule rspine_cong, rule tele_all_mono[OF tele_fresh[OF assms]], rule agree_fresh)

lemma rep_bopen_fv: "Rep_tm (bopen B (tFVar x)) = instB [FVar x] 0 (Rep_body B)"
  by (simp add: bopen.rep_eq inst0_def tFVar.rep_eq)

lemma fresh_body: "bMaxFV B < x \<Longrightarrow> x \<notin> fvars (Rep_body B)"
  using fvars_le_mfv[of x "Rep_body B"] by (auto simp: bMaxFV.rep_eq)

lemma rspine_append:
  "length xs \<le> arity e \<Longrightarrow>
   rspine M \<sigma> \<rho> e stk (xs @ ys) =
   (rspine M \<sigma> \<rho> e stk xs \<and> rspine M \<sigma> \<rho> (skip e (length xs)) (rev xs @ stk) ys)"
proof (induction xs arbitrary: e stk)
  case (Cons x xs)
  from arity_ForallE[of "length xs" e] Cons.prems obtain A B where e: "e = ForallE A B" by auto
  with Cons.IH[of B "x # stk"] Cons.prems show ?case by auto
qed simp

lemma interp_mkApps:
  "interp M \<sigma> (mkApps h as) \<rho> stk =
   foldl aapp (interp M \<sigma> h \<rho> stk) (map (\<lambda>a. interp M \<sigma> a \<rho> stk) as)"
  by (induction as arbitrary: h) simp_all

lemma lvals_map: "p \<in> list.set ps \<Longrightarrow> lvals ps (map f ps) p = f p"
  by (simp add: lvals_def map_of_zip_map)

lemma bvars_stack:
  "length vs = np + nf \<Longrightarrow> map (\<lambda>i. rev vs ! i) (rev [nf..<nf + np]) = take np vs"
  by (rule nth_equalityI) (auto simp: rev_nth)

text \<open>The same leading binder types.\<close>
fun tele_eq :: "nat \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "tele_eq 0 a b = True"
| "tele_eq (Suc n) (ForallE A B) (ForallE A' B') = (A = A' \<and> tele_eq n B B')"
| "tele_eq (Suc n) a b = False"

lemma tele_eq_code [code]:
  "tele_eq n a b = (if n = 0 then True else
     case a of ForallE A B \<Rightarrow> (case b of ForallE A' B' \<Rightarrow> A = A' \<and> tele_eq (n - 1) B B' | _ \<Rightarrow> False)
     | _ \<Rightarrow> False)"
  by (cases n; cases a; cases b) simp_all

lemma tele_eq_arity: "tele_eq n a b \<Longrightarrow> n \<le> arity a"
  by (induction n a b rule: tele_eq.induct) auto

lemma tele_eq_rspine:
  "tele_eq (length vs) a b \<Longrightarrow> rspine M \<sigma> \<rho> a stk vs = rspine M \<sigma> \<rho> b stk vs"
proof (induction vs arbitrary: a b stk)
  case (Cons v vs)
  then show ?case by (cases a; cases b) auto
qed simp

lemma tele_eq_paramsV:
  "tele_eq n a b \<Longrightarrow> paramsV M \<sigma> \<rho> a stk n body = paramsV M \<sigma> \<rho> b stk n body"
proof (induction n arbitrary: a b stk)
  case (Suc n)
  then show ?case by (cases a; cases b) auto
qed simp

section \<open>The sorts of the fields\<close>

definition level_le :: "level \<Rightarrow> level \<Rightarrow> bool" where
  "level_le u l \<equiv> equivL_dec (level.Max u l) l"

lemma level_leD: "level_le u l \<Longrightarrow> evalL \<sigma> u \<le> evalL \<sigma> l"
  using equivL_dec_sound[of "level.Max u l" l]
  by (auto simp: level_le_def equivL_def max_def split: if_splits)

text \<open>
  Of the \<open>n\<close> remaining binders of \<open>T\<close>, the last \<open>nf\<close> are fields: their types are types in
  a sort below \<open>l\<close>. The binders are opened with new variables.
\<close>
primrec tele_ok :: "senv \<Rightarrow> level \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> bool" where
  "tele_ok C l nf 0 \<Gamma> T = True"
| "tele_ok C l nf (Suc n) \<Gamma> T = (case tview T of
      VPi A B \<Rightarrow>
        (nf \<le> n \<or> (case schk C (RSort \<Gamma> A) of Some (PLvl u) \<Rightarrow> level_le u l | _ \<Rightarrow> False)) \<and>
        (let x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV B)) in
         tele_ok C l nf n (cext x A \<Gamma>) (bopen B (tFVar x)))
    | _ \<Rightarrow> False)"

lemma tele_ok_code [code]:
  "tele_ok C l nf n \<Gamma> T = (if n = 0 then True else case tview T of
      VPi A B \<Rightarrow>
        (nf \<le> n - 1 \<or> (case schk C (RSort \<Gamma> A) of Some (PLvl u) \<Rightarrow> level_le u l | _ \<Rightarrow> False)) \<and>
        (let x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV B)) in
         tele_ok C l nf (n - 1) (cext x A \<Gamma>) (bopen B (tFVar x)))
    | _ \<Rightarrow> False)"
proof (cases n)
  case (Suc m)
  show ?thesis unfolding Suc by (simp cong: view.case_cong)
qed simp

lemma (in smodel) tele_ok_sound:
  "tele_ok C l nf n \<Gamma> T \<Longrightarrow> n \<le> arity (Rep_tm T) \<Longrightarrow> length pv = n - nf \<Longrightarrow>
   ctxs M \<sigma> \<rho> \<Gamma> \<Longrightarrow> rspine M \<sigma> \<rho> (Rep_tm T) [] pv \<Longrightarrow> nf = 0 \<or> 0 < evalL \<sigma> l \<Longrightarrow>
   structE M \<sigma> \<rho> (skip (Rep_tm T) (n - nf)) (rev pv) (min nf n) \<in> elts (sortV (evalL \<sigma> l))"
proof (induction n arbitrary: \<Gamma> T \<rho> pv)
  case 0
  then show ?case by (simp add: sortV_one')
next
  case (Suc n)
  from Suc.prems(1) obtain A B where T: "tview T = VPi A B"
    and fld: "nf \<le> n \<or> (case schk C (RSort \<Gamma> A) of Some (PLvl u) \<Rightarrow> level_le u l | _ \<Rightarrow> False)"
    and rest: "tele_ok C l nf n (cext (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV B))) A \<Gamma>)
        (bopen B (tFVar (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV B)))))"
    by (auto split: view.splits simp: Let_def)
  define x where "x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV B))"
  let ?T' = "bopen B (tFVar x)" and ?B = "Rep_body B"
  from tview_eqs(6)[OF T] have rep: "Rep_tm T = ForallE (Rep_tm A) ?B"
    by (simp add: tPi.rep_eq)
  have rep': "Rep_tm ?T' = instB [FVar x] 0 ?B" by (rule rep_bopen_fv)
  have xB: "x \<notin> fvars ?B"
    using tfresh_gt[of "max (tMaxFV A) (bMaxFV B)" \<Gamma>] by (intro fresh_body) (simp add: x_def)
  have lcx: "lcAt 0 (FVar x)" by simp
  from Suc.prems(2) rep have arB: "n \<le> arity ?B" by simp
  then have ar': "n \<le> arity (Rep_tm ?T')" by (simp add: rep')
  have ctx': "ctxs M \<sigma> (\<rho>(x := v)) (cext x A \<Gamma>)" if "v \<in> elts (sem M \<sigma> \<rho> A)" for v
    using Suc.prems(4) x_def _ that by (rule ctxs_extend) simp
  show ?case
  proof (cases "nf \<le> n")
    case True
    with Suc.prems(3) obtain v pv' where pv: "pv = v # pv'" and lpv: "length pv' = n - nf"
      by (cases pv) (auto simp: Suc_diff_le)
    from Suc.prems(5) pv rep have v: "v \<in> elts (sem M \<sigma> \<rho> A)"
      and sp: "rspine M \<sigma> \<rho> ?B [v] pv'" by (simp_all add: sem_rep)
    define \<rho>' where "\<rho>' = \<rho>(x := v)"
    have \<rho>'x: "interp M \<sigma> (FVar x) \<rho>' [] = v" by (simp add: \<rho>'_def)
    have fr: "structE M \<sigma> \<rho>' e stk k = structE M \<sigma> \<rho> e stk k"
      "rspine M \<sigma> \<rho>' e stk vs = rspine M \<sigma> \<rho> e stk vs" if "x \<notin> fvars e" for e stk k vs
      unfolding \<rho>'_def using that by (rule structE_fresh, rule rspine_fresh)
    have "rspine M \<sigma> \<rho>' (Rep_tm ?T') [] pv' = rspine M \<sigma> \<rho>' ?B [v] pv'"
      unfolding rep' using rspine_instB[OF lcx, of pv' ?B 0 "[]" M \<sigma> \<rho>'] lpv arB
      by (simp only: \<rho>'x) simp
    with sp fr(2)[OF xB] have "rspine M \<sigma> \<rho>' (Rep_tm ?T') [] pv'" by simp
    from Suc.IH[OF rest[folded x_def] ar' lpv ctx'[OF v, folded \<rho>'_def] this Suc.prems(6)]
    have 1: "structE M \<sigma> \<rho>' (skip (Rep_tm ?T') (n - nf)) (rev pv') (min nf n) \<in> elts (sortV (evalL \<sigma> l))" .
    have 2: "skip (Rep_tm ?T') (n - nf) = instB [FVar x] (n - nf) (skip ?B (n - nf))"
      using arB by (simp add: rep' skip_instB)
    have 3: "min nf n \<le> arity (skip ?B (n - nf))"
      using arB True by (simp add: arity_skip)
    have 4: "x \<notin> fvars (skip ?B (n - nf))" using xB fvars_skip by blast
    have "structE M \<sigma> \<rho>' (instB [FVar x] (n - nf) (skip ?B (n - nf))) (rev pv') (min nf n) =
        structE M \<sigma> \<rho>' (skip ?B (n - nf)) (rev pv' @ [v]) (min nf n)"
      using structE_instB[OF lcx 3, of "n - nf" "rev pv'" M \<sigma> \<rho>'] lpv
      by (simp only: \<rho>'x) simp
    with 1 2 fr(1)[OF 4]
    have "structE M \<sigma> \<rho> (skip ?B (n - nf)) (rev pv' @ [v]) (min nf n) \<in> elts (sortV (evalL \<sigma> l))"
      by simp
    with True pv rep show ?thesis by (simp add: Suc_diff_le min_def)
  next
    case False
    with Suc.prems(3) have pv: "pv = []" and nf: "Suc n \<le> nf" by auto
    from Suc.prems(6) nf have pos: "0 < evalL \<sigma> l" by auto
    from fld False obtain u where u: "schk C (RSort \<Gamma> A) = Some (PLvl u)" and le: "level_le u l"
      by (auto split: option.splits resp.splits)
    from schk_sound[OF u] Suc.prems(4) have Au: "sem M \<sigma> \<rho> A \<in> elts (sortV (evalL \<sigma> u))" by simp
    have A: "sem M \<sigma> \<rho> A \<in> elts (sortV (evalL \<sigma> l))"
      by (rule sortV_mono[OF level_leD[OF le] pos Au])
    have "structE M \<sigma> \<rho> ?B [v] n \<in> elts (sortV (evalL \<sigma> l))" if v: "v \<in> elts (sem M \<sigma> \<rho> A)" for v
    proof -
      define \<rho>' where "\<rho>' = \<rho>(x := v)"
      have \<rho>'x: "interp M \<sigma> (FVar x) \<rho>' [] = v" by (simp add: \<rho>'_def)
      have fr: "structE M \<sigma> \<rho>' ?B stk k = structE M \<sigma> \<rho> ?B stk k" for stk k
        unfolding \<rho>'_def using xB by (rule structE_fresh)
      have "rspine M \<sigma> \<rho>' (Rep_tm ?T') [] []" by simp
      from Suc.IH[OF rest[folded x_def] ar' _ ctx'[OF v, folded \<rho>'_def] this Suc.prems(6)] nf
      have "structE M \<sigma> \<rho>' (Rep_tm ?T') [] n \<in> elts (sortV (evalL \<sigma> l))" by (simp add: min_def)
      moreover have "structE M \<sigma> \<rho>' (instB [FVar x] 0 ?B) [] n = structE M \<sigma> \<rho>' ?B [v] n"
        using structE_instB[OF lcx arB, of 0 "[]" M \<sigma> \<rho>'] by (simp only: \<rho>'x) simp
      ultimately show ?thesis by (simp add: rep' fr)
    qed
    with A pos nf pv rep show ?thesis
      by (simp add: min_def sem_rep sortV_Sigma)
  qed
qed

section \<open>Adding a structure\<close>

text \<open>Name, constructor, universe parameters, type, type of the constructor, parameters, fields.\<close>
type_synonym sdecl = "name \<times> name \<times> name list \<times> tm \<times> tm \<times> nat \<times> nat"

definition ext_struct :: "senv \<Rightarrow> sdecl \<Rightarrow> senv" where
  "ext_struct C d = (case d of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     C\<lparr>s_const := (s_const C)(S \<mapsto> (ps, tyS), ctor \<mapsto> (ps, cty)),
       s_struct := (s_struct C)(S \<mapsto> (ctor, np, nf))\<rparr>)"

definition add_struct :: "model \<Rightarrow> sdecl \<Rightarrow> model" where
  "add_struct M d = (case d of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     M\<lparr>m_const := (m_const M)(
       S := \<lambda>ns. paramsV M (lvals ps ns) (\<lambda>_. 0) (Rep_tm cty) [] np
               (\<lambda>stk. structE M (lvals ps ns) (\<lambda>_. 0) (skip (Rep_tm cty) np) stk nf),
       ctor := \<lambda>ns. paramsV M (lvals ps ns) (\<lambda>_. 0) (Rep_tm cty) [] (np + nf)
               (\<lambda>stk. tupV (rev (take nf stk))))\<rparr>)"

text \<open>The type of a binder mentions declared constants and parameters only, and no variables.\<close>
definition good :: "senv \<Rightarrow> name list \<Rightarrow> expr \<Rightarrow> bool" where
  "good C ps A \<equiv> list_all (\<lambda>x. s_const C x \<noteq> None) (econsts A) \<and>
     list_all (\<lambda>p. p \<in> list.set ps) (eparams A) \<and> nofv A"

lift_definition tarity :: "tm \<Rightarrow> nat" is arity .
lift_definition ttele_all :: "(expr \<Rightarrow> bool) \<Rightarrow> tm \<Rightarrow> nat \<Rightarrow> bool" is tele_all .
lift_definition ttele_eq :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" is tele_eq .
lift_definition tskip :: "tm \<Rightarrow> nat \<Rightarrow> expr" is skip .

definition ok_struct :: "senv \<Rightarrow> sdecl \<Rightarrow> bool" where
  "ok_struct C d = (case d of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     S \<noteq> ctor \<and> s_const C S = None \<and> s_const C ctor = None \<and>
     np + nf \<le> tarity cty \<and> ttele_all (good C ps) cty (np + nf) \<and>
     list_all (\<lambda>x. s_const C x \<noteq> None) (tconsts tyS) \<and>
     list_all (\<lambda>x. s_const C x \<noteq> None \<or> x = S) (tconsts cty) \<and>
     ttele_eq np tyS cty \<and>
     tskip cty (np + nf) = mkApps (Const S (map level.Param ps)) (map BVar (rev [nf..<nf + np])) \<and>
     (case tskip tyS np of
        Sort l \<Rightarrow> (nf = 0 \<or> equivL_dec (level.Max (level.Succ level.Zero) l) l) \<and>
          tele_ok C l nf (np + nf) cnil cty
      | _ \<Rightarrow> False))"

lemma good_agree:
  assumes g: "tele_all (good C ps) e n"
    and "m_proj M1 = m_proj M2" "m_lit M1 = m_lit M2"
    and mc: "\<And>x. s_const C x \<noteq> None \<Longrightarrow> m_const M1 x = m_const M2 x"
    and \<sigma>: "\<And>p. p \<in> list.set ps \<Longrightarrow> \<sigma>1 p = \<sigma>2 p"
  shows "tele_all (agree M1 \<sigma>1 \<rho>1 M2 \<sigma>2 \<rho>2) e n"
  using g
proof (rule tele_all_mono)
  fix A assume "good C ps A"
  then show "agree M1 \<sigma>1 \<rho>1 M2 \<sigma>2 \<rho>2 A"
    using assms(2,3) mc \<sigma> by (intro agreeI) (auto simp: good_def list_all_iff)
qed

theorem inv_struct:
  assumes inv: "inv M C" and ok: "ok_struct C (S, ctor, ps, tyS, cty, np, nf)"
  shows "inv (add_struct M (S, ctor, ps, tyS, cty, np, nf)) (ext_struct C (S, ctor, ps, tyS, cty, np, nf))"
proof -
  let ?d = "(S, ctor, ps, tyS, cty, np, nf)"
  let ?M = "add_struct M ?d" and ?C = "ext_struct C ?d"
  let ?e = "Rep_tm cty" and ?\<rho>0 = "\<lambda>_::fvarId. 0::V"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C"
    by (simp_all add: inv_def)
  from inv have sm: "smodel M C" by (rule inv_smodel)
  from ok obtain l where ne: "S \<noteq> ctor" and newS: "s_const C S = None" and newc: "s_const C ctor = None"
    and ar: "np + nf \<le> arity ?e" and gd: "tele_all (good C ps) ?e (np + nf)"
    and ctS: "\<And>x. x \<in> list.set (tconsts tyS) \<Longrightarrow> s_const C x \<noteq> None"
    and ctc: "\<And>x. x \<in> list.set (tconsts cty) \<Longrightarrow> s_const C x \<noteq> None \<or> x = S"
    and teq: "tele_eq np (Rep_tm tyS) ?e"
    and res: "skip ?e (np + nf) = mkApps (Const S (map level.Param ps)) (map BVar (rev [nf..<nf + np]))"
    and srt: "skip (Rep_tm tyS) np = Sort l"
    and pos: "nf = 0 \<or> equivL_dec (level.Max (level.Succ level.Zero) l) l"
    and tok: "tele_ok C l nf (np + nf) cnil cty"
    by (auto simp: ok_struct_def tarity.rep_eq ttele_all.rep_eq ttele_eq.rep_eq tskip.rep_eq
        list_all_iff split: expr.splits)
  have lpos: "nf = 0 \<or> 0 < evalL \<sigma> l" for \<sigma>
  proof (cases "nf = 0")
    case False
    with pos have "equivL_dec (level.Max (level.Succ level.Zero) l) l" by simp
    from equivL_dec_sound[OF this] show ?thesis
      by (auto simp: equivL_def max_def split: if_splits dest: spec[of _ \<sigma>])
  qed simp
  have nbS: "S \<notin> base_names" and nbc: "ctor \<notin> base_names"
    using base_declared[OF be] newS newc by blast+
  have mc: "m_const ?M x = m_const M x" if "s_const C x \<noteq> None" for x
    using that newS newc by (auto simp: add_struct_def)
  have mS: "m_const ?M S ns = paramsV M (lvals ps ns) ?\<rho>0 ?e [] np
      (\<lambda>stk. structE M (lvals ps ns) ?\<rho>0 (skip ?e np) stk nf)" for ns
    using ne by (simp add: add_struct_def)
  have mctor: "m_const ?M ctor ns = paramsV M (lvals ps ns) ?\<rho>0 ?e [] (np + nf)
      (\<lambda>stk. tupV (rev (take nf stk)))" for ns
    by (simp add: add_struct_def)
  have mpl: "m_proj ?M = m_proj M" "m_lit ?M = m_lit M" by (simp_all add: add_struct_def)
  have sc: "s_const ?C x = s_const C x" if "s_const C x \<noteq> None" for x
    using that newS newc by (auto simp: ext_struct_def)
  have scS: "s_const ?C S = Some (ps, tyS)" using ne by (simp add: ext_struct_def)
  have scc: "s_const ?C ctor = Some (ps, cty)" by (simp add: ext_struct_def)
  have sco: "s_const ?C x = Some y \<Longrightarrow> x \<noteq> S \<Longrightarrow> x \<noteq> ctor \<Longrightarrow> s_const C x = Some y" for x y
    by (simp add: ext_struct_def)
  have dm: "s_const ?C x \<noteq> None" if "s_const C x \<noteq> None" for x
    using sc[OF that] that by simp
  have sd: "s_defn ?C = s_defn C" by (simp add: ext_struct_def)
  have same: "sem ?M \<sigma> \<rho> t = sem M \<sigma> \<rho> t"
    if "\<And>x. x \<in> list.set (tconsts t) \<Longrightarrow> s_const C x \<noteq> None" for \<sigma> \<rho> t
    by (rule sem_cong1) (use that mc mpl in auto)

  text \<open>The telescope of the constructor means the same in both models, for suitable levels.\<close>
  have ag: "tele_all (agree M1 \<sigma>1 \<rho>1 M2 \<sigma>2 \<rho>2) ?e (np + nf)"
    if "M1 = M \<or> M1 = ?M" "M2 = M \<or> M2 = ?M" "\<And>p. p \<in> list.set ps \<Longrightarrow> \<sigma>1 p = \<sigma>2 p"
    for M1 M2 \<sigma>1 \<sigma>2 \<rho>1 \<rho>2
    using gd
  proof (rule good_agree)
    fix x assume "s_const C x \<noteq> None"
    from mc[OF this] that(1,2) show "m_const M1 x = m_const M2 x" by auto
  qed (use that mpl in auto)
  have agp: "tele_all (agree M1 \<sigma>1 \<rho>1 M2 \<sigma>2 \<rho>2) ?e np"
    if "M1 = M \<or> M1 = ?M" "M2 = M \<or> M2 = ?M" "\<And>p. p \<in> list.set ps \<Longrightarrow> \<sigma>1 p = \<sigma>2 p"
    for M1 M2 \<sigma>1 \<sigma>2 \<rho>1 \<rho>2
    by (rule tele_all_le[OF ag[OF that] le_add1])
  have agf: "tele_all (agree M1 \<sigma>1 \<rho>1 M2 \<sigma>2 \<rho>2) (skip ?e np) nf"
    if "M1 = M \<or> M1 = ?M" "M2 = M \<or> M2 = ?M" "\<And>p. p \<in> list.set ps \<Longrightarrow> \<sigma>1 p = \<sigma>2 p"
    for M1 M2 \<sigma>1 \<sigma>2 \<rho>1 \<rho>2
    using ag[OF that] ar by (intro tele_all_skip) auto

  text \<open>The type constant, applied to parameters.\<close>
  have Sapp: "foldl aapp (m_const ?M S ns) pv =
      (if rspine M \<sigma> \<rho> ?e [] pv then structE M \<sigma> \<rho> (skip ?e np) (rev pv) nf else 0)"
    if lp: "length pv = np" and \<sigma>: "\<And>p. p \<in> list.set ps \<Longrightarrow> lvals ps ns p = \<sigma> p" for ns pv \<sigma> \<rho>
  proof -
    have 1: "rspine M (lvals ps ns) ?\<rho>0 ?e [] pv = rspine M \<sigma> \<rho> ?e [] pv"
      using agp[of M M "lvals ps ns" \<sigma> ?\<rho>0 \<rho>] \<sigma> lp by (intro rspine_cong) auto
    have 2: "structE M (lvals ps ns) ?\<rho>0 (skip ?e np) stk nf = structE M \<sigma> \<rho> (skip ?e np) stk nf" for stk
      using agf[of M M "lvals ps ns" \<sigma> ?\<rho>0 \<rho>] \<sigma> by (intro structE_cong) auto
    from paramsV_apps[OF lp, of ?e M "lvals ps ns" ?\<rho>0 "[]"] ar show ?thesis
      by (simp add: mS 1 2)
  qed

  text \<open>The constructor, applied to parameters and fields.\<close>
  have Capp: "foldl aapp (m_const ?M ctor ns) vs = tupV (drop np vs)"
    if lv: "length vs = np + nf" and \<sigma>: "\<And>p. p \<in> list.set ps \<Longrightarrow> lvals ps ns p = \<sigma> p"
      and r: "rspine M \<sigma> \<rho> ?e [] vs" for ns vs \<sigma> \<rho>
  proof -
    have "rspine M (lvals ps ns) ?\<rho>0 ?e [] vs = rspine M \<sigma> \<rho> ?e [] vs"
      using ag[of M M "lvals ps ns" \<sigma> ?\<rho>0 \<rho>] \<sigma> lv by (intro rspine_cong) auto
    with paramsV_apps[OF lv ar, of M "lvals ps ns" ?\<rho>0 "[]"] r lv show ?thesis
      by (simp add: mctor rev_take)
  qed

  have lv_inst: "lvals ps (map (evalL \<sigma>) us) p = evalL \<sigma> (inst_params ps us p)"
    if "length us = length ps" "p \<in> list.set ps" for \<sigma> p and us :: "level list"
    using that by (rule lvals_inst)

  from nbS nbc have neb:
    "S \<noteq> (Name STR ''Nat'')" "S \<noteq> (Name STR ''Nat.zero'')" "S \<noteq> (Name STR ''Nat.succ'')" "S \<noteq> (Name STR ''Nat.rec'')"
    "S \<noteq> (Name STR ''Eq'')" "S \<noteq> (Name STR ''Eq.refl'')" "S \<noteq> (Name STR ''Eq.rec'')"
    "ctor \<noteq> (Name STR ''Nat'')" "ctor \<noteq> (Name STR ''Nat.zero'')" "ctor \<noteq> (Name STR ''Nat.succ'')" "ctor \<noteq> (Name STR ''Nat.rec'')"
    "ctor \<noteq> (Name STR ''Eq'')" "ctor \<noteq> (Name STR ''Eq.refl'')" "ctor \<noteq> (Name STR ''Eq.rec'')"
    by (simp_all add: base_names_def)
  have bv': "base_vals ?M"
    using bv neb by (simp add: base_vals_def add_struct_def)

  have ht: "has_type ?C b qs e" if "has_type C b qs e" for b qs e
    using that sc[of b] by (auto simp: has_type_def)
  have be': "base_env ?C"
    unfolding base_env_def
  proof (intro conjI ballI)
    fix b assume "b \<in> base_names"
    with be show "s_defn ?C b = None" by (simp add: base_env_def sd)
  qed (use be in \<open>auto simp: base_env_def intro: ht\<close>)

  have cl': "closed_env ?C"
    unfolding closed_env_def
  proof (intro conjI allI impI ballI)
    fix x qs \<tau> y
    assume a: "s_const ?C x = Some (qs, \<tau>)" "x \<notin> base_names" "y \<in> list.set (tconsts \<tau>)"
    consider "x = S" | "x = ctor" | "x \<noteq> S" "x \<noteq> ctor" by blast
    then show "s_const ?C y \<noteq> None"
    proof cases
      case 1
      with a scS have "\<tau> = tyS" by simp
      with a ctS show ?thesis by (intro dm) auto
    next
      case 2
      with a scc have "\<tau> = cty" by simp
      with a ctc[of y] scS dm[of y] show ?thesis by auto
    next
      case 3
      from sco[OF a(1) 3] cl a show ?thesis unfolding closed_env_def by (intro dm) blast
    qed
  next
    fix x qs w k
    assume "s_defn ?C x = Some (qs, w, k)"
    with cl show "s_const ?C x \<noteq> None" unfolding closed_env_def sd by (intro dm) blast
  next
    fix x qs w k y
    assume "s_defn ?C x = Some (qs, w, k)" "y \<in> list.set (tconsts w)"
    with cl show "s_const ?C y \<noteq> None" unfolding closed_env_def sd by (intro dm) blast
  next
    fix S' ctor' np' nf'
    assume st: "s_struct ?C S' = Some (ctor', np', nf')"
    show "s_const ?C S' \<noteq> None"
    proof (cases "S' = S")
      case True
      with scS show ?thesis by simp
    next
      case False
      with st have "s_struct C S' = Some (ctor', np', nf')" by (simp add: ext_struct_def)
      with cl show ?thesis unfolding closed_env_def by (intro dm) blast
    qed
  next
    fix S' ctor' np' nf' qs cty'
    assume st: "s_struct ?C S' = Some (ctor', np', nf')" and ct: "s_const ?C ctor' = Some (qs, cty')"
    show "tele_closed ?C (Rep_tm cty') (np' + nf')"
    proof (cases "S' = S")
      case True
      with st have "ctor' = ctor" "np' = np" "nf' = nf" by (simp_all add: ext_struct_def)
      with ct scc have "cty' = cty" by simp
      moreover from gd have "tele_closed ?C ?e (np + nf)"
        by (rule tele_all_mono) (auto simp: good_def list_all_iff dm)
      ultimately show ?thesis using \<open>np' = np\<close> \<open>nf' = nf\<close> by simp
    next
      case False
      with st have st0: "s_struct C S' = Some (ctor', np', nf')" by (simp add: ext_struct_def)
      with so obtain qs' cty'' where ct0: "s_const C ctor' = Some (qs', cty'')"
        unfolding structs_ok_def by blast
      with sc[of ctor'] ct have "s_const C ctor' = Some (qs, cty')" by simp
      with cl st0 have "tele_closed C (Rep_tm cty') (np' + nf')" unfolding closed_env_def by blast
      then show ?thesis by (rule tele_all_mono) (use dm in blast)
    qed
  qed

  have d': "defs_ok ?M ?C"
    unfolding defs_ok_def
  proof (intro conjI allI impI)
    fix x qs \<tau> \<sigma> \<rho> and us :: "level list"
    assume a: "s_const ?C x = Some (qs, \<tau>)" "x \<notin> base_names" "length us = length qs"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params qs us p)" and ?ns = "map (evalL \<sigma>) us"
    consider "x = S" | "x = ctor" | "x \<noteq> S" "x \<noteq> ctor" by blast
    then show "m_const ?M x ?ns \<in> elts (sem ?M ?\<sigma> \<rho> \<tau>)"
    proof cases
      case 1
      with a scS have eq: "qs = ps" "\<tau> = tyS" by simp_all
      have lv: "\<And>p. p \<in> list.set ps \<Longrightarrow> lvals ps ?ns p = ?\<sigma> p"
        using lv_inst a(3) eq by simp
      let ?body = "\<lambda>stk. structE M ?\<sigma> \<rho> (skip ?e np) stk nf"
      have "m_const ?M S ?ns = paramsV M ?\<sigma> \<rho> ?e [] np ?body"
      proof -
        have "structE M (lvals ps ?ns) ?\<rho>0 (skip ?e np) stk nf = ?body stk" for stk
          using agf[of M M "lvals ps ?ns" ?\<sigma> ?\<rho>0 \<rho>] lv by (intro structE_cong) auto
        moreover have "paramsV M (lvals ps ?ns) ?\<rho>0 ?e [] np b = paramsV M ?\<sigma> \<rho> ?e [] np b" for b
          using agp[of M M "lvals ps ?ns" ?\<sigma> ?\<rho>0 \<rho>] lv by (intro paramsV_cong) auto
        ultimately show ?thesis by (simp add: mS)
      qed
      also have "\<dots> = paramsV M ?\<sigma> \<rho> (Rep_tm tyS) [] np ?body"
        using tele_eq_paramsV[OF teq] by simp
      also have "\<dots> \<in> elts (interp M ?\<sigma> (Rep_tm tyS) \<rho> [])"
      proof (rule paramsV_mem)
        show "np \<le> arity (Rep_tm tyS)" using teq by (rule tele_eq_arity)
      next
        fix vs assume lvs: "length vs = np" and r: "rspine M ?\<sigma> \<rho> (Rep_tm tyS) [] vs"
        with tele_eq_rspine[of vs "Rep_tm tyS" ?e] teq have r': "rspine M ?\<sigma> \<rho> ?e [] vs" by simp
        from smodel.tele_ok_sound[OF sm tok, where pv = vs and \<sigma> = ?\<sigma> and \<rho> = \<rho>] ar lvs r' lpos[of ?\<sigma>]
        have "structE M ?\<sigma> \<rho> (skip ?e np) (rev vs) nf \<in> elts (sortV (evalL ?\<sigma> l))" by simp
        then show "?body (rev vs @ []) \<in> elts (interp M ?\<sigma> (skip (Rep_tm tyS) np) \<rho> (rev vs @ []))"
          by (simp add: srt)
      qed
      finally show ?thesis using 1 eq same[of tyS ?\<sigma> \<rho>] ctS by (simp add: sem_rep)
    next
      case 2
      with a scc have eq: "qs = ps" "\<tau> = cty" by simp_all
      have lv: "\<And>p. p \<in> list.set ps \<Longrightarrow> lvals ps ?ns p = ?\<sigma> p"
        using lv_inst a(3) eq by simp
      let ?body = "\<lambda>stk. tupV (rev (take nf stk))"
      have "m_const ?M ctor ?ns = paramsV ?M ?\<sigma> \<rho> ?e [] (np + nf) ?body"
        using ag[of M ?M "lvals ps ?ns" ?\<sigma> ?\<rho>0 \<rho>] lv
        by (simp add: mctor) (intro paramsV_cong, auto)
      also have "\<dots> \<in> elts (interp ?M ?\<sigma> ?e \<rho> [])"
      proof (rule paramsV_mem[OF ar])
        fix vs assume lvs: "length vs = np + nf" and r: "rspine ?M ?\<sigma> \<rho> ?e [] vs"
        let ?pv = "take np vs" and ?fs = "drop np vs"
        have "rspine ?M ?\<sigma> \<rho> ?e [] vs = rspine M ?\<sigma> \<rho> ?e [] vs"
          using ag[of ?M M ?\<sigma> ?\<sigma> \<rho> \<rho>] lvs by (intro rspine_cong) auto
        with r have rM: "rspine M ?\<sigma> \<rho> ?e [] (?pv @ ?fs)" by simp
        have lpv: "length ?pv = np" using lvs by simp
        from rM rspine_append[of ?pv ?e M ?\<sigma> \<rho> "[]" ?fs] ar lpv
        have rp: "rspine M ?\<sigma> \<rho> ?e [] ?pv" and rf: "rspine M ?\<sigma> \<rho> (skip ?e np) (rev ?pv) ?fs"
          by simp_all
        have "lvals ps (map ?\<sigma> ps) p = ?\<sigma> p" if "p \<in> list.set ps" for p
          using that by (rule lvals_map)
        from Sapp[where ns = "map ?\<sigma> ps" and \<sigma> = ?\<sigma> and \<rho> = \<rho>, OF lpv this] rp
        have "foldl aapp (m_const ?M S (map ?\<sigma> ps)) ?pv = structE M ?\<sigma> \<rho> (skip ?e np) (rev ?pv) nf"
          by simp
        moreover have "interp ?M ?\<sigma> (skip ?e (np + nf)) \<rho> (rev vs) =
            foldl aapp (m_const ?M S (map ?\<sigma> ps)) ?pv"
        proof -
          have "map (\<lambda>a. interp ?M ?\<sigma> a \<rho> (rev vs)) (map BVar (rev [nf..<nf + np])) = take np vs"
            unfolding bvars_stack[OF lvs, symmetric] using lvs by (auto simp: add.commute)
          moreover have "interp ?M ?\<sigma> (Const S (map level.Param ps)) \<rho> (rev vs) =
              m_const ?M S (map ?\<sigma> ps)"
            by (simp add: comp_def)
          ultimately show ?thesis by (simp only: res interp_mkApps)
        qed
        moreover from tupV_mem[OF rf] lvs
        have "tupV ?fs \<in> elts (structE M ?\<sigma> \<rho> (skip ?e np) (rev ?pv) nf)" by simp
        ultimately show "?body (rev vs @ []) \<in> elts (interp ?M ?\<sigma> (skip ?e (np + nf)) \<rho> (rev vs @ []))"
          using lvs by (simp add: rev_take)
      qed
      finally show ?thesis using 2 eq by (simp add: sem_rep)
    next
      case 3
      from sco[OF a(1) 3] have x: "s_const C x = Some (qs, \<tau>)" .
      with cl a have "\<And>y. y \<in> list.set (tconsts \<tau>) \<Longrightarrow> s_const C y \<noteq> None"
        unfolding closed_env_def by blast
      from same[OF this] have "sem ?M ?\<sigma> \<rho> \<tau> = sem M ?\<sigma> \<rho> \<tau>" .
      moreover from d x a have "m_const M x ?ns \<in> elts (sem M ?\<sigma> \<rho> \<tau>)"
        unfolding defs_ok_def by blast
      ultimately show ?thesis using mc[of x] x by simp
    qed
  next
    fix x qs w k \<sigma> \<rho> and us :: "level list"
    assume a: "s_defn ?C x = Some (qs, w, k)" and len: "length us = length qs"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params qs us p)"
    from a have a0: "s_defn C x = Some (qs, w, k)" by (simp add: sd)
    with cl have x: "s_const C x \<noteq> None"
      and "\<And>y. y \<in> list.set (tconsts w) \<Longrightarrow> s_const C y \<noteq> None"
      unfolding closed_env_def by blast+
    from same[OF this(2)] have "sem ?M ?\<sigma> \<rho> w = sem M ?\<sigma> \<rho> w" .
    moreover from d a0 len have "m_const M x (map (evalL \<sigma>) us) = sem M ?\<sigma> \<rho> w"
      unfolding defs_ok_def by blast
    ultimately show "m_const ?M x (map (evalL \<sigma>) us) = sem ?M ?\<sigma> \<rho> w" using mc[OF x] by simp
  qed

  have so': "structs_ok ?M ?C"
  proof -
    define C0 where "C0 = (ext_struct C ?d)\<lparr>s_struct := s_struct C\<rparr>"
    have c0: "s_const C0 = s_const ?C" "s_struct C0 = s_struct C" by (simp_all add: C0_def)
    have old: "structs_ok ?M C0"
      using so cl
    proof (rule structs_ok_agree)
      fix x assume "s_const C x \<noteq> None"
      then show "m_const ?M x = m_const M x" "s_const C0 x = s_const C x"
        using mc sc by (simp_all add: c0)
    qed (simp_all add: mpl c0)
    show ?thesis
      unfolding structs_ok_def
    proof (intro conjI allI impI)
      fix S' i v
      from old show "m_proj ?M S' i v = projV i v" by (simp add: structs_ok_def)
    next
      fix S' ctor' np' nf'
      assume st: "s_struct ?C S' = Some (ctor', np', nf')"
      show "\<exists>ps cty. s_const ?C ctor' = Some (ps, cty) \<and> np' + nf' \<le> arity (Rep_tm cty) \<and>
        (\<forall>us \<sigma> \<rho>. length us = length ps \<longrightarrow>
           (\<forall>pv. length pv = np' \<longrightarrow> foldl aapp (m_const ?M S' (map (evalL \<sigma>) us)) pv \<noteq> 0 \<longrightarrow>
              foldl aapp (m_const ?M S' (map (evalL \<sigma>) us)) pv =
              structE ?M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (skip (Rep_tm cty) np') (rev pv) nf') \<and>
           (\<forall>vs. length vs = np' + nf' \<longrightarrow>
              rspine ?M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (Rep_tm cty) [] vs \<longrightarrow>
              foldl aapp (m_const ?M ctor' (map (evalL \<sigma>) us)) vs = tupV (drop np' vs)))"
      proof (cases "S' = S")
        case False
        with st have "s_struct C0 S' = Some (ctor', np', nf')" by (simp add: c0 ext_struct_def)
        from old[unfolded structs_ok_def, THEN conjunct2, rule_format, OF this]
        show ?thesis unfolding c0 .
      next
        case True
        with st have eq: "ctor' = ctor" "np' = np" "nf' = nf" by (simp_all add: ext_struct_def)
        show ?thesis
          unfolding eq True
        proof (intro exI[of _ ps] exI[of _ cty] conjI allI impI)
          show "s_const ?C ctor = Some (ps, cty)" by (rule scc)
          show "np + nf \<le> arity ?e" by (rule ar)
        next
          fix \<sigma> \<rho> pv and us :: "level list"
          let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params ps us p)"
          assume len: "length us = length ps" and lp: "length pv = np"
            and nz: "foldl aapp (m_const ?M S (map (evalL \<sigma>) us)) pv \<noteq> 0"
          have "structE ?M ?\<sigma> \<rho> (skip ?e np) (rev pv) nf = structE M ?\<sigma> \<rho> (skip ?e np) (rev pv) nf"
            using agf[of ?M M ?\<sigma> ?\<sigma> \<rho> \<rho>] by (intro structE_cong) auto
          with Sapp[where ns = "map (evalL \<sigma>) us" and \<sigma> = ?\<sigma> and \<rho> = \<rho>, OF lp lv_inst[OF len]] nz
          show "foldl aapp (m_const ?M S (map (evalL \<sigma>) us)) pv =
              structE ?M ?\<sigma> \<rho> (skip ?e np) (rev pv) nf"
            by (simp split: if_splits)
        next
          fix \<sigma> \<rho> vs and us :: "level list"
          let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params ps us p)"
          assume len: "length us = length ps" and lv: "length vs = np + nf"
            and r: "rspine ?M ?\<sigma> \<rho> ?e [] vs"
          have "rspine ?M ?\<sigma> \<rho> ?e [] vs = rspine M ?\<sigma> \<rho> ?e [] vs"
            using ag[of ?M M ?\<sigma> ?\<sigma> \<rho> \<rho>] lv by (intro rspine_cong) auto
          with r Capp[where ns = "map (evalL \<sigma>) us" and \<sigma> = ?\<sigma> and \<rho> = \<rho>, OF lv lv_inst[OF len]]
          show "foldl aapp (m_const ?M ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs)" by simp
        qed
      qed
    qed
  qed
  have no': "natops_ok ?M ?C"
    by (rule natops_ok_agree[OF no]) (use newS newc in \<open>auto simp: add_struct_def ext_struct_def\<close>)
  from inv have lc: "lits_closed C" and lo: "lits_ok M C" by (simp_all add: inv_def)
  have nsS: "s_struct C S = None"
    using cl newS unfolding closed_env_def by (cases "s_struct C S") fastforce+
  have lc': "lits_closed ?C"
    by (rule lits_closed_mono[OF lc]) (use dm sd in \<open>auto simp: ext_struct_def\<close>)
  have lo': "lits_ok ?M ?C"
    by (rule lits_ok_agree[OF lo lc cl mpl(1) mpl(2) mc])
      (use newc newS nsS in \<open>auto simp: ext_struct_def sd split: if_splits\<close>)
  from bv' be' d' cl' so' no' lc' lo' show ?thesis by (simp add: inv_def)
qed

section \<open>Definitions that are structures built from their parameters\<close>

text \<open>
  Recording what \<open>lit_data\<close> finds for a definition (\<open>s_litdef\<close>), once the constructor
  application under its parameters is checked (\<open>s_lit_ok\<close>), with the constants it mentions
  declared.
\<close>
definition lit_entry :: "senv \<Rightarrow> name \<Rightarrow> (fvarId list \<times> tm list \<times> tm) option" where
  "lit_entry C D = (case s_defn C D of Some (ps, v, h) \<Rightarrow> lit_data v | None \<Rightarrow> None)"

definition ext_lit :: "senv \<Rightarrow> name \<Rightarrow> senv" where
  "ext_lit C D = C\<lparr>s_litdef := (s_litdef C)(D := lit_entry C D)\<rparr>"

definition ok_lit :: "senv \<Rightarrow> name \<Rightarrow> bool" where
  "ok_lit C D = (case s_defn C D of
      Some (ps, v, h) \<Rightarrow> (case lit_data v of
          Some (xs, As, t) \<Rightarrow>
            list_all (\<lambda>u. list_all (\<lambda>x. s_const C x \<noteq> None) (tconsts u)) (t # As) \<and> s_lit_ok C v
        | None \<Rightarrow> False)
    | None \<Rightarrow> False)"

theorem inv_lit:
  assumes inv: "inv M C" and ok: "ok_lit C D"
  shows "inv M (ext_lit C D)"
proof -
  let ?C = "ext_lit C D"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C" and lc: "lits_closed C" and lo: "lits_ok M C"
    by (simp_all add: inv_def)
  from inv have sm: "smodel M C" by (rule inv_smodel)
  from ok obtain ps v h xs As t where df: "s_defn C D = Some (ps, v, h)"
    and ld: "lit_data v = Some (xs, As, t)"
    and ct: "\<forall>u \<in> list.set (t # As). \<forall>x \<in> list.set (tconsts u). s_const C x \<noteq> None"
    and lok: "s_lit_ok C v"
    by (auto simp: ok_lit_def list_all_iff split: option.splits)
  have le: "lit_entry C D = Some (xs, As, t)" by (simp add: lit_entry_def df ld)
  have sc: "s_const ?C = s_const C" "s_defn ?C = s_defn C" "s_struct ?C = s_struct C"
    "s_natop ?C = s_natop C" "s_rule ?C = s_rule C"
    by (simp_all add: ext_lit_def)
  have sl: "s_litdef ?C = (s_litdef C)(D := Some (xs, As, t))"
    by (simp add: ext_lit_def le)
  have ic: "is_ctor ?C = is_ctor C" by (rule is_ctor_cong) (simp_all add: sc)
  have reach: "lit_reach ?C = lit_reach C" by (rule lit_reach_cong[OF ic])
  have nok: "node_ok ?C = node_ok C" by (rule node_ok_cong[OF ic sc(3)])
  from be have "base_env ?C" by (simp add: base_env_def has_type_def sc)
  moreover from d have "defs_ok M ?C" by (simp add: defs_ok_def sc)
  moreover from cl have "closed_env ?C" by (simp add: closed_env_def sc)
  moreover from so have "structs_ok M ?C" by (simp add: structs_ok_def sc)
  moreover from no have "natops_ok M ?C" by (simp add: natops_ok_def sc)
  moreover from lc df ct have "lits_closed ?C" by (auto simp: lits_closed_def sc sl)
  moreover have "lits_ok M ?C"
    unfolding lits_ok_def sc sl reach nok
  proof (intro allI impI)
    fix D' xs' As' t'
    assume a: "((s_litdef C)(D := Some (xs, As, t))) D' = Some (xs', As', t')"
    show "distinct xs' \<and> length As' = length xs' \<and>
      (\<forall>ps v h \<sigma> \<rho>. s_defn C D' = Some (ps, v, h) \<longrightarrow>
         (\<forall>j < length xs'. \<rho> (xs' ! j) \<in> elts (sem M \<sigma> \<rho> (As' ! j))) \<longrightarrow>
         foldl aapp (sem M \<sigma> \<rho> v) (map \<rho> xs') = sem M \<sigma> \<rho> t') \<and>
      (\<forall>\<sigma> \<rho> u. (\<forall>j < length xs'. \<rho> (xs' ! j) \<in> elts (sem M \<sigma> \<rho> (As' ! j))) \<longrightarrow>
         u \<in> lit_reach C t' \<longrightarrow> node_ok C M \<sigma> \<rho> u)"
    proof (cases "D' = D")
      case True
      with a have eq: "xs' = xs" "As' = As" "t' = t" by simp_all
      show ?thesis
        unfolding eq True
        using smodel.s_lit_ok_sound[OF sm lok ld] df by auto
    next
      case False
      with a have "s_litdef C D' = Some (xs', As', t')" by simp
      with lo show ?thesis unfolding lits_ok_def by blast
    qed
  qed
  ultimately show ?thesis using bv by (simp add: inv_def)
qed

section \<open>Lists of definitions and structures\<close>

datatype item = Def ddecl | Struct sdecl | LitDef name

primrec ext_item :: "senv \<Rightarrow> item \<Rightarrow> senv" where
  "ext_item C (Def d) = ext1 C d"
| "ext_item C (Struct d) = ext_struct C d"
| "ext_item C (LitDef D) = ext_lit C D"

primrec add_item :: "model \<Rightarrow> item \<Rightarrow> model" where
  "add_item M (Def d) = add1 M d"
| "add_item M (Struct d) = add_struct M d"
| "add_item M (LitDef D) = M"

primrec ok_item :: "senv \<Rightarrow> item \<Rightarrow> bool" where
  "ok_item C (Def d) = ok1 C d"
| "ok_item C (Struct d) = ok_struct C d"
| "ok_item C (LitDef D) = ok_lit C D"

primrec ok_items :: "senv \<Rightarrow> item list \<Rightarrow> bool" where
  "ok_items C [] = True"
| "ok_items C (i # is) = (ok_item C i \<and> ok_items (ext_item C i) is)"

theorem inv_items:
  "inv M C \<Longrightarrow> ok_items C is \<Longrightarrow> inv (foldl add_item M is) (foldl ext_item C is)"
proof (induction "is" arbitrary: M C)
  case (Cons i "is")
  have "inv (add_item M i) (ext_item C i)"
  proof (cases i)
    case (Def d)
    obtain c ps ty v h where d: "d = (c, ps, ty, v, h)" by (cases d)
    from Cons.prems inv_step[of M C c ps ty v h] show ?thesis by (simp add: Def d)
  next
    case (Struct d)
    obtain S ctor ps tyS cty np nf where d: "d = (S, ctor, ps, tyS, cty, np, nf)" by (cases d)
    from Cons.prems inv_struct[of M C S ctor ps tyS cty np nf] show ?thesis by (simp add: Struct d)
  next
    case (LitDef D)
    from Cons.prems inv_lit[of M C D] show ?thesis by (simp add: LitDef)
  qed
  with Cons show ?case by simp
qed simp

section \<open>Axioms\<close>

text \<open>
  An axiom is interpreted by \<open>0\<close>, the proof. That its statement holds in the model is not
  checked by computation; it is a premise, to be proved for each axiom.
\<close>
type_synonym adecl = "name \<times> name list \<times> tm"

definition ext_ax :: "senv \<Rightarrow> adecl \<Rightarrow> senv" where
  "ext_ax C d = (case d of (c, ps, ty) \<Rightarrow> C\<lparr>s_const := (s_const C)(c \<mapsto> (ps, ty))\<rparr>)"

definition add_ax :: "model \<Rightarrow> adecl \<Rightarrow> model" where
  "add_ax M d = (case d of (c, ps, ty) \<Rightarrow> M\<lparr>m_const := (m_const M)(c := \<lambda>_. 0)\<rparr>)"

definition ok_ax :: "senv \<Rightarrow> adecl \<Rightarrow> bool" where
  "ok_ax C d = (case d of (c, ps, ty) \<Rightarrow>
     s_const C c = None \<and> list_all (\<lambda>x. s_const C x \<noteq> None) (tconsts ty))"

text \<open>
  A constant with a given value, which lies in the type that is declared for it: for what the
  model has by itself, like \<open>Acc\<close> (\<open>CIC_Acc\<close>).
\<close>
definition add_val :: "model \<Rightarrow> name \<Rightarrow> (nat list \<Rightarrow> V) \<Rightarrow> model" where
  "add_val M c f = M\<lparr>m_const := (m_const M)(c := f)\<rparr>"

theorem inv_val:
  assumes inv: "inv M C" and ok: "ok_ax C (c, ps, ty)"
    and val: "\<And>us \<sigma> \<rho>. length us = length ps \<Longrightarrow>
      f (map (evalL \<sigma>) us) \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> ty)"
  shows "inv (add_val M c f) (ext_ax C (c, ps, ty))"
proof -
  let ?M = "add_val M c f" and ?C = "ext_ax C (c, ps, ty)"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C"
    by (simp_all add: inv_def)
  from ok have new: "s_const C c = None"
    and cty: "\<And>x. x \<in> list.set (tconsts ty) \<Longrightarrow> s_const C x \<noteq> None"
    by (auto simp: ok_ax_def list_all_iff)
  have nb: "c \<notin> base_names" using base_declared[OF be] new by blast
  have mc: "m_const ?M x = m_const M x" if "s_const C x \<noteq> None" for x
    using that new by (auto simp: add_val_def)
  have sc: "s_const ?C x = s_const C x" if "s_const C x \<noteq> None" for x
    using that new by (auto simp: ext_ax_def)
  have sco: "s_const ?C x = Some y \<Longrightarrow> x \<noteq> c \<Longrightarrow> s_const C x = Some y" for x y
    by (simp add: ext_ax_def)
  have scc: "s_const ?C c = Some (ps, ty)" by (simp add: ext_ax_def)
  have dm: "s_const ?C x \<noteq> None" if "s_const C x \<noteq> None" for x
    using sc[OF that] that by simp
  have sd: "s_defn ?C = s_defn C" and ss: "s_struct ?C = s_struct C" by (simp_all add: ext_ax_def)
  have same: "sem ?M \<sigma> \<rho> t = sem M \<sigma> \<rho> t"
    if "\<And>x. x \<in> list.set (tconsts t) \<Longrightarrow> s_const C x \<noteq> None" for \<sigma> \<rho> t
    by (rule sem_cong1) (use that mc in \<open>auto simp: add_val_def\<close>)

  from nb have ne: "c \<noteq> (Name STR ''Nat'')" "c \<noteq> (Name STR ''Nat.zero'')" "c \<noteq> (Name STR ''Nat.succ'')" "c \<noteq> (Name STR ''Nat.rec'')"
      "c \<noteq> (Name STR ''Eq'')" "c \<noteq> (Name STR ''Eq.refl'')" "c \<noteq> (Name STR ''Eq.rec'')"
    by (simp_all add: base_names_def)
  have bv': "base_vals ?M"
    using bv ne by (simp add: base_vals_def add_val_def)

  have ht: "has_type ?C b qs e" if "has_type C b qs e" for b qs e
    using that sc[of b] by (auto simp: has_type_def)
  have be': "base_env ?C"
    unfolding base_env_def
  proof (intro conjI ballI)
    fix b assume "b \<in> base_names"
    with be show "s_defn ?C b = None" by (simp add: base_env_def sd)
  qed (use be in \<open>auto simp: base_env_def intro: ht\<close>)

  have cl': "closed_env ?C"
    unfolding closed_env_def
  proof (intro conjI allI impI ballI)
    fix x qs \<tau> y
    assume a: "s_const ?C x = Some (qs, \<tau>)" "x \<notin> base_names" "y \<in> list.set (tconsts \<tau>)"
    show "s_const ?C y \<noteq> None"
    proof (cases "x = c")
      case True
      with a scc have "\<tau> = ty" by simp
      with a cty show ?thesis by (intro dm) auto
    next
      case False
      from sco[OF a(1) False] cl a show ?thesis unfolding closed_env_def by (intro dm) blast
    qed
  next
    fix x qs w k
    assume "s_defn ?C x = Some (qs, w, k)"
    with cl show "s_const ?C x \<noteq> None" unfolding closed_env_def sd by (intro dm) blast
  next
    fix x qs w k y
    assume "s_defn ?C x = Some (qs, w, k)" "y \<in> list.set (tconsts w)"
    with cl show "s_const ?C y \<noteq> None" unfolding closed_env_def sd by (intro dm) blast
  next
    fix S ctor np nf
    assume "s_struct ?C S = Some (ctor, np, nf)"
    with cl show "s_const ?C S \<noteq> None" unfolding closed_env_def ss by (intro dm) blast
  next
    fix S ctor np nf qs cty'
    assume st: "s_struct ?C S = Some (ctor, np, nf)" and ct: "s_const ?C ctor = Some (qs, cty')"
    from st have st0: "s_struct C S = Some (ctor, np, nf)" by (simp add: ss)
    with so obtain qs' cty'' where ct0: "s_const C ctor = Some (qs', cty'')"
      unfolding structs_ok_def by blast
    with sc[of ctor] ct have "s_const C ctor = Some (qs, cty')" by simp
    with cl st0 have "tele_closed C (Rep_tm cty') (np + nf)" unfolding closed_env_def by blast
    then show "tele_closed ?C (Rep_tm cty') (np + nf)"
      by (rule tele_all_mono) (use dm in blast)
  qed

  have d': "defs_ok ?M ?C"
    unfolding defs_ok_def
  proof (intro conjI allI impI)
    fix x qs \<tau> \<sigma> \<rho> and us :: "level list"
    assume a: "s_const ?C x = Some (qs, \<tau>)" "x \<notin> base_names" "length us = length qs"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params qs us p)"
    show "m_const ?M x (map (evalL \<sigma>) us) \<in> elts (sem ?M ?\<sigma> \<rho> \<tau>)"
    proof (cases "x = c")
      case True
      with a scc have eq: "\<tau> = ty" "qs = ps" by simp_all
      from val[of us \<sigma> \<rho>] a(3) same[of ty ?\<sigma> \<rho>] cty True eq show ?thesis
        by (simp add: add_val_def)
    next
      case False
      from sco[OF a(1) False] have x: "s_const C x = Some (qs, \<tau>)" .
      with cl a have "\<And>y. y \<in> list.set (tconsts \<tau>) \<Longrightarrow> s_const C y \<noteq> None"
        unfolding closed_env_def by blast
      from same[OF this] have "sem ?M ?\<sigma> \<rho> \<tau> = sem M ?\<sigma> \<rho> \<tau>" .
      moreover from d x a have "m_const M x (map (evalL \<sigma>) us) \<in> elts (sem M ?\<sigma> \<rho> \<tau>)"
        unfolding defs_ok_def by blast
      ultimately show ?thesis using mc[of x] x by simp
    qed
  next
    fix x qs w k \<sigma> \<rho> and us :: "level list"
    assume a: "s_defn ?C x = Some (qs, w, k)" and len: "length us = length qs"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params qs us p)"
    from a have a0: "s_defn C x = Some (qs, w, k)" by (simp add: sd)
    with cl have x: "s_const C x \<noteq> None"
      and "\<And>y. y \<in> list.set (tconsts w) \<Longrightarrow> s_const C y \<noteq> None"
      unfolding closed_env_def by blast+
    from same[OF this(2)] have "sem ?M ?\<sigma> \<rho> w = sem M ?\<sigma> \<rho> w" .
    moreover from d a0 len have "m_const M x (map (evalL \<sigma>) us) = sem M ?\<sigma> \<rho> w"
      unfolding defs_ok_def by blast
    ultimately show "m_const ?M x (map (evalL \<sigma>) us) = sem ?M ?\<sigma> \<rho> w" using mc[OF x] by simp
  qed

  have so': "structs_ok ?M ?C"
    using so cl
  proof (rule structs_ok_agree)
    fix x assume "s_const C x \<noteq> None"
    then show "m_const ?M x = m_const M x" "s_const ?C x = s_const C x" by (rule mc, rule sc)
  qed (simp_all add: add_val_def ext_ax_def)
  have no': "natops_ok ?M ?C"
    by (rule natops_ok_agree[OF no]) (use new in \<open>auto simp: add_val_def ext_ax_def\<close>)
  from inv have lc: "lits_closed C" and lo: "lits_ok M C" by (simp_all add: inv_def)
  have lc': "lits_closed ?C"
    by (rule lits_closed_mono[OF lc]) (use dm sd in \<open>auto simp: ext_ax_def\<close>)
  have lo': "lits_ok ?M ?C"
    by (rule lits_ok_agree[OF lo lc cl _ _ mc]) (use new in \<open>auto simp: add_val_def ext_ax_def\<close>)
  from bv' be' d' cl' so' no' lc' lo' show ?thesis by (simp add: inv_def)


qed

theorem inv_ax:
  assumes inv: "inv M C" and ok: "ok_ax C (c, ps, ty)"
    and holds: "\<And>\<sigma> \<rho>. 0 \<in> elts (sem M \<sigma> \<rho> ty)"
  shows "inv (add_ax M (c, ps, ty)) (ext_ax C (c, ps, ty))"
proof -
  have "add_ax M (c, ps, ty) = add_val M c (\<lambda>_. 0)" by (simp add: add_ax_def add_val_def)
  with inv_val[OF inv ok, of "\<lambda>_. 0"] holds show ?thesis by simp
qed

lemma inv_ax':
  assumes "inv M C" "ok_ax C d" "\<And>\<sigma> \<rho>. 0 \<in> elts (sem M \<sigma> \<rho> (snd (snd d)))"
  shows "inv (add_ax M d) (ext_ax C d)"
  using assms by (cases d) (auto intro: inv_ax)

section \<open>Operations on natural numbers\<close>

text \<open>
  A declared constant that is an operation on natural numbers in the model may be taken for it
  by the checker.
\<close>
definition ext_natop :: "senv \<Rightarrow> name \<Rightarrow> natfn \<Rightarrow> senv" where
  "ext_natop C c opn = C\<lparr>s_natop := (s_natop C)(c \<mapsto> opn)\<rparr>"

theorem inv_natop:
  assumes inv: "inv M C" and dc: "s_const C c \<noteq> None"
    and op: "\<And>m n. aapp (aapp (m_const M c []) (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
      m_lit M (literal.Nat (nat_op opn m n))"
  shows "inv M (ext_natop C c (FOp opn))"
proof -
  let ?C = "ext_natop C c (FOp opn)"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C"
    by (simp_all add: inv_def)
  have sc: "s_const ?C = s_const C" "s_defn ?C = s_defn C" "s_struct ?C = s_struct C"
    "s_litdef ?C = s_litdef C"
    by (simp_all add: ext_natop_def)
  have icg: "is_ctor ?C = is_ctor C" by (rule is_ctor_cong) (simp_all add: sc)
  from inv have "lits_closed ?C" "lits_ok M ?C"
    by (simp_all add: inv_def lits_closed_def lits_ok_def sc lit_reach_cong[OF icg] node_ok_cong[OF icg sc(3)])
  from be have "base_env ?C" by (simp add: base_env_def has_type_def sc)
  moreover from d have "defs_ok M ?C" by (simp add: defs_ok_def sc)
  moreover from cl have "closed_env ?C" by (simp add: closed_env_def sc)
  moreover from so have "structs_ok M ?C" by (simp add: structs_ok_def sc)
  moreover from no dc op have "natops_ok M ?C" by (auto simp: natops_ok_def ext_natop_def)
  ultimately show ?thesis using bv \<open>lits_closed ?C\<close> \<open>lits_ok M ?C\<close> by (simp add: inv_def)
qed

text \<open>
  A constant may be taken for one that is rewritten with an equation on literals: the checker
  looks at the equation when it uses it.
\<close>
theorem inv_nateqn:
  assumes inv: "inv M C"
  shows "inv M (ext_natop C c (FEqn E))"
proof -
  let ?C = "ext_natop C c (FEqn E)"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C"
    by (simp_all add: inv_def)
  have sc: "s_const ?C = s_const C" "s_defn ?C = s_defn C" "s_struct ?C = s_struct C"
    "s_litdef ?C = s_litdef C"
    by (simp_all add: ext_natop_def)
  have icg: "is_ctor ?C = is_ctor C" by (rule is_ctor_cong) (simp_all add: sc)
  from inv have "lits_closed ?C" "lits_ok M ?C"
    by (simp_all add: inv_def lits_closed_def lits_ok_def sc lit_reach_cong[OF icg] node_ok_cong[OF icg sc(3)])
  from be have "base_env ?C" by (simp add: base_env_def has_type_def sc)
  moreover from d have "defs_ok M ?C" by (simp add: defs_ok_def sc)
  moreover from cl have "closed_env ?C" by (simp add: closed_env_def sc)
  moreover from so have "structs_ok M ?C" by (simp add: structs_ok_def sc)
  moreover from no have "natops_ok M ?C" by (auto simp: natops_ok_def ext_natop_def)
  ultimately show ?thesis using bv \<open>lits_closed ?C\<close> \<open>lits_ok M ?C\<close> by (simp add: inv_def)
qed

section \<open>Rules by equations\<close>

text \<open>
  Recording a rule (\<open>s_rule\<close>) needs nothing: the checker makes sure of every use. The
  constant \<open>c\<close> of the rule gets an entry too, if it has none, so that it is not unfolded.
\<close>
definition ext_rule :: "senv \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> name \<Rightarrow> senv" where
  "ext_rule C R n c np E = C\<lparr>s_rule :=
     (let rs = (case s_rule C R of Some (n', rs) \<Rightarrow> if n' = n then rs else [] | None \<Rightarrow> []);
          old = (case s_rule C c of Some r \<Rightarrow> r | None \<Rightarrow> (0, []))
      in (s_rule C)(c \<mapsto> old, R \<mapsto> (n, (c, np, E) # rs)))\<rparr>"

theorem inv_rule:
  assumes inv: "inv M C"
  shows "inv M (ext_rule C R n c np E)"
proof -
  let ?C = "ext_rule C R n c np E"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C"
    by (simp_all add: inv_def)
  have sc: "s_const ?C = s_const C" "s_defn ?C = s_defn C" "s_struct ?C = s_struct C"
    "s_natop ?C = s_natop C" "s_litdef ?C = s_litdef C"
    by (simp_all add: ext_rule_def)
  have icg: "is_ctor ?C = is_ctor C" by (rule is_ctor_cong) (simp_all add: sc)
  from inv have "lits_closed ?C" "lits_ok M ?C"
    by (simp_all add: inv_def lits_closed_def lits_ok_def sc lit_reach_cong[OF icg] node_ok_cong[OF icg sc(3)])
  from be have "base_env ?C" by (simp add: base_env_def has_type_def sc)
  moreover from d have "defs_ok M ?C" by (simp add: defs_ok_def sc)
  moreover from cl have "closed_env ?C" by (simp add: closed_env_def sc)
  moreover from so have "structs_ok M ?C" by (simp add: structs_ok_def sc)
  moreover from no have "natops_ok M ?C" by (simp add: natops_ok_def sc)
  ultimately show ?thesis using bv \<open>lits_closed ?C\<close> \<open>lits_ok M ?C\<close> by (simp add: inv_def)
qed

end

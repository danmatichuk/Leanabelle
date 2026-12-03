theory CIC_Model_Ext
  imports CIC_Struct
begin

text \<open>
  Extending a model by definitions and theorems, one at a time: a new constant is interpreted
  by the value of its body. If the body checks against the declared type in the environment so
  far, the extended model satisfies the conditions for the extended environment.
\<close>

section \<open>Adding one declaration\<close>

text \<open>The level assignment that gives the parameters \<open>ps\<close> the values \<open>ns\<close>.\<close>
definition lvals :: "name list \<Rightarrow> nat list \<Rightarrow> name \<Rightarrow> nat" where
  "lvals ps ns p = (case map_of (zip ps ns) p of Some n \<Rightarrow> n | None \<Rightarrow> 0)"

lemma lvals_inst:
  assumes "length us = length ps" "p \<in> list.set ps"
  shows "lvals ps (map (evalL \<sigma>) us) p = evalL \<sigma> (inst_params ps us p)"
proof -
  from assms obtain u where u: "map_of (zip ps us) p = Some u"
    by (metis map_of_zip_is_Some option.exhaust not_Some_eq)
  then have "map_of (zip ps (map (evalL \<sigma>) us)) p = Some (evalL \<sigma> u)"
    by (simp add: zip_map2 map_of_map[unfolded comp_def] map_of_eq_Some_iff
        flip: map_of_map)
  with u show ?thesis by (simp add: lvals_def inst_params_def)
qed

text \<open>
  A declaration: name, universe parameters, type, body, and the height if it is a definition
  that unfolds (\<open>None\<close> for a theorem).
\<close>
type_synonym ddecl = "name \<times> name list \<times> tm \<times> tm \<times> nat option"

definition ext1 :: "senv \<Rightarrow> ddecl \<Rightarrow> senv" where
  "ext1 C d = (case d of (c, ps, ty, v, h) \<Rightarrow>
     C\<lparr>s_const := (s_const C)(c \<mapsto> (ps, ty)),
       s_defn := (case h of Some n \<Rightarrow> (s_defn C)(c \<mapsto> (ps, v, n)) | None \<Rightarrow> s_defn C),
       s_litdef := (s_litdef C)(c := None)\<rparr>)"

definition add1 :: "model \<Rightarrow> ddecl \<Rightarrow> model" where
  "add1 M d = (case d of (c, ps, ty, v, h) \<Rightarrow>
     M\<lparr>m_const := (m_const M)(c := \<lambda>ns. sem M (lvals ps ns) (\<lambda>_. 0) v)\<rparr>)"

text \<open>
  What is checked for a new declaration: the name is new; type and body mention only declared
  constants, only the declared universe parameters and no free variables; and the body has the
  type.
\<close>
definition ok1 :: "senv \<Rightarrow> ddecl \<Rightarrow> bool" where
  "ok1 C d = (case d of (c, ps, ty, v, h) \<Rightarrow>
     s_const C c = None \<and>
     list_all (\<lambda>x. s_const C x \<noteq> None) (tconsts v @ tconsts ty) \<and>
     list_all (\<lambda>p. p \<in> list.set ps) (tparams v @ tparams ty) \<and>
     tnofv v \<and> tnofv ty \<and> s_value_ok C v ty)"

text \<open>The types of the first \<open>n\<close> binders mention only declared constants.\<close>
abbreviation tele_closed :: "senv \<Rightarrow> expr \<Rightarrow> nat \<Rightarrow> bool" where
  "tele_closed C \<equiv> tele_all (\<lambda>A. \<forall>x \<in> list.set (econsts A). s_const C x \<noteq> None)"

text \<open>
  Types and bodies in the environment mention only declared constants, and what unfolds is
  declared. The same for structures and the types of their parameters and fields.
\<close>
definition closed_env :: "senv \<Rightarrow> bool" where
  "closed_env C \<equiv>
     (\<forall>c ps \<tau>. s_const C c = Some (ps, \<tau>) \<longrightarrow> c \<notin> base_names \<longrightarrow>
        (\<forall>x \<in> list.set (tconsts \<tau>). s_const C x \<noteq> None)) \<and>
     (\<forall>c ps v h. s_defn C c = Some (ps, v, h) \<longrightarrow>
        s_const C c \<noteq> None \<and> (\<forall>x \<in> list.set (tconsts v). s_const C x \<noteq> None)) \<and>
     (\<forall>S ctor np nf. s_struct C S = Some (ctor, np, nf) \<longrightarrow>
        s_const C S \<noteq> None \<and>
        (\<forall>ps cty. s_const C ctor = Some (ps, cty) \<longrightarrow> tele_closed C (Rep_tm cty) (np + nf)))"

text \<open>
  What is recorded for definitions with their bodies (\<open>s_litdef\<close>) is for declared definitions,
  and the body and the types of the parameters mention only declared constants.
\<close>
definition lits_closed :: "senv \<Rightarrow> bool" where
  "lits_closed C \<equiv>
     (\<forall>D xs As t. s_litdef C D = Some (xs, As, t) \<longrightarrow>
        s_defn C D \<noteq> None \<and>
        (\<forall>u \<in> list.set (t # As). \<forall>x \<in> list.set (tconsts u). s_const C x \<noteq> None))"

definition inv :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "inv M C \<equiv> base_vals M \<and> base_env C \<and> defs_ok M C \<and> closed_env C \<and> structs_ok M C \<and>
     natops_ok M C \<and> lits_closed C \<and> lits_ok M C"

lemma inv_smodel: "inv M C \<Longrightarrow> smodel M C"
  unfolding inv_def by (blast intro: smodel_base structs_projs)

lemma lits_closed_mono:
  assumes "lits_closed C" "s_litdef C' = s_litdef C"
    "\<And>x. s_defn C x \<noteq> None \<Longrightarrow> s_defn C' x \<noteq> None"
    "\<And>x. s_const C x \<noteq> None \<Longrightarrow> s_const C' x \<noteq> None"
  shows "lits_closed C'"
  using assms unfolding lits_closed_def by (metis (no_types, lifting))

lemma mkApps_consts: "econsts (mkApps h bs) = econsts h @ concat (map econsts bs)"
  by (induction bs arbitrary: h) simp_all

lemma tconsts_tApps: "list.set (tconsts (tApps h bs)) = list.set (tconsts h) \<union> (\<Union>b \<in> list.set bs. list.set (tconsts b))"
  by transfer (auto simp: mkApps_consts)

lemma tconsts_tProj: "tconsts (tProj S i u) = tconsts u"
  by transfer simp

lemma tconsts_tConst: "tconsts (tConst c vs) = [c]"
  by transfer simp

text \<open>The parts of a recorded body mention only constants of the body.\<close>
lemma reach_consts: "u \<in> lit_reach C t \<Longrightarrow> list.set (tconsts u) \<subseteq> list.set (tconsts t)"
proof (induction rule: lit_reach.induct)
  case (proj u S i u1)
  with tview_eqs(9)[OF proj.hyps(2)] show ?case by (simp add: tconsts_tProj)
next
  case (arg u h bs c vs b)
  from tspine_eq[OF arg.hyps(2)] arg.hyps(5) arg.IH show ?case by (auto simp: tconsts_tApps)
qed simp

lemma reach_head:
  "u \<in> lit_reach C t \<Longrightarrow> tspine u = (h, bs) \<Longrightarrow> tview h = VConst c vs \<Longrightarrow> c \<in> list.set (tconsts t)"
  using reach_consts[of u C t] tspine_eq[of u h bs] tview_eqs(3)[of h c vs]
  by (auto simp: tconsts_tApps tconsts_tConst)

lemma reach_mono:
  assumes "u \<in> lit_reach C t" and "\<And>c. c \<in> list.set (tconsts t) \<Longrightarrow> is_ctor C c \<Longrightarrow> is_ctor C' c"
  shows "u \<in> lit_reach C' t"
  using assms(1)
proof (induction rule: lit_reach.induct)
  case root
  show ?case by (rule lit_reach.root)
next
  case (proj u S i u1)
  from lit_reach.proj[OF proj.IH proj.hyps(2)] show ?case .
next
  case (arg u h bs c vs b)
  from assms(2)[OF reach_head[OF arg.hyps(1,2,3)] arg.hyps(4)]
  have "is_ctor C' c" .
  from lit_reach.arg[OF arg.IH arg.hyps(2,3) this arg.hyps(5)] show ?case .
qed

lemma is_ctor_cong:
  assumes "s_const C' = s_const C" "s_struct C' = s_struct C"
  shows "is_ctor C' = is_ctor C"
proof
  fix c show "is_ctor C' c = is_ctor C c" unfolding is_ctor_def assms ..
qed

lemma lit_reach_cong: "is_ctor C' = is_ctor C \<Longrightarrow> lit_reach C' = lit_reach C"
proof (intro HOL.ext set_eqI iffI)
  fix t u assume ic: "is_ctor C' = is_ctor C"
  show "u \<in> lit_reach C' t \<Longrightarrow> u \<in> lit_reach C t" by (erule reach_mono) (simp add: ic)
  show "u \<in> lit_reach C t \<Longrightarrow> u \<in> lit_reach C' t" by (erule reach_mono) (simp add: ic)
qed

lemma node_ok_cong:
  assumes "is_ctor C' = is_ctor C" "s_struct C' = s_struct C"
  shows "node_ok C' = node_ok C"
proof (intro HOL.ext)
  fix M \<sigma> \<rho> u show "node_ok C' M \<sigma> \<rho> u = node_ok C M \<sigma> \<rho> u" unfolding node_ok_def assms ..
qed

text \<open>What is recorded carries over to a model that agrees on what is declared.\<close>
lemma lits_ok_agree:
  assumes lo: "lits_ok M C" and lc: "lits_closed C" and cl: "closed_env C"
    and pr: "m_proj M' = m_proj M" and lit: "m_lit M' = m_lit M"
    and mc: "\<And>x. s_const C x \<noteq> None \<Longrightarrow> m_const M' x = m_const M x"
    and sl: "s_litdef C' = s_litdef C"
    and sd: "\<And>x. s_defn C x \<noteq> None \<Longrightarrow> s_defn C' x = s_defn C x"
    and st: "\<And>S c np nf. s_struct C' S = Some (c, np, nf) \<Longrightarrow> s_const C c \<noteq> None \<Longrightarrow>
      s_struct C S = Some (c, np, nf)"
    and sc: "\<And>x. s_const C x \<noteq> None \<Longrightarrow> s_const C' x = s_const C x"
    and st2: "\<And>S y. s_struct C S = Some y \<Longrightarrow> s_struct C' S = Some y"
  shows "lits_ok M' C'"
proof -
  have same: "sem M' \<sigma> \<rho> t = sem M \<sigma> \<rho> t"
    if "\<And>x. x \<in> list.set (tconsts t) \<Longrightarrow> s_const C x \<noteq> None" for \<sigma> \<rho> t
    by (rule sem_cong1) (use that mc pr lit in auto)
  have ic: "is_ctor C' c = is_ctor C c" if dc: "s_const C c \<noteq> None" for c
  proof
    assume "is_ctor C' c"
    then obtain ps cty S np nf where ct: "s_const C' c = Some (ps, cty)" and rh: "tres_head cty = Some S"
      and s': "s_struct C' S = Some (c, np, nf)"
      by (auto simp: is_ctor_def split: option.splits)
    from st[OF s' dc] sc[OF dc] ct rh show "is_ctor C c"
      unfolding is_ctor_def by (cases "s_const C c") auto
  next
    assume "is_ctor C c"
    then obtain ps cty S np nf where ct: "s_const C c = Some (ps, cty)" and rh: "tres_head cty = Some S"
      and s0: "s_struct C S = Some (c, np, nf)"
      by (auto simp: is_ctor_def split: option.splits)
    from st2[OF s0] sc[OF dc] ct rh show "is_ctor C' c" by (simp add: is_ctor_def)
  qed
  show ?thesis
    unfolding lits_ok_def
  proof (intro allI impI)
    fix D xs As t
    assume l': "s_litdef C' D = Some (xs, As, t)"
    with sl have l: "s_litdef C D = Some (xs, As, t)" by simp
    from lo l have d0: "distinct xs" "length As = length xs" unfolding lits_ok_def by blast+
    from lc l have dD: "s_defn C D \<noteq> None"
      and ct: "\<And>u x. u \<in> list.set (t # As) \<Longrightarrow> x \<in> list.set (tconsts u) \<Longrightarrow> s_const C x \<noteq> None"
      unfolding lits_closed_def by blast+
    have cT: "\<And>x. x \<in> list.set (tconsts t) \<Longrightarrow> s_const C x \<noteq> None" using ct[of t] by auto
    have icT: "is_ctor C' c = is_ctor C c" if "c \<in> list.set (tconsts t)" for c
      using ic cT[OF that] by blast
    have reach: "lit_reach C' t = lit_reach C t"
      using reach_mono[of _ C t C'] reach_mono[of _ C' t C] icT by blast
    have sA: "sem M' \<sigma> \<rho> (As ! j) = sem M \<sigma> \<rho> (As ! j)" if "j < length xs" for \<sigma> \<rho> j
    proof (rule same)
      fix x assume "x \<in> list.set (tconsts (As ! j))"
      moreover from that \<open>length As = length xs\<close> have "As ! j \<in> list.set (t # As)" by simp
      ultimately show "s_const C x \<noteq> None" by (rule ct[rotated])
    qed
    have F1: "\<forall>ps v h \<sigma> \<rho>. s_defn C' D = Some (ps, v, h) \<longrightarrow>
        (\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M' \<sigma> \<rho> (As ! j))) \<longrightarrow>
        foldl aapp (sem M' \<sigma> \<rho> v) (map \<rho> xs) = sem M' \<sigma> \<rho> t"
    proof (intro allI impI)
      fix ps v h \<sigma> \<rho>
      assume d': "s_defn C' D = Some (ps, v, h)"
        and r: "\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M' \<sigma> \<rho> (As ! j))"
      from d' sd[OF dD] have d: "s_defn C D = Some (ps, v, h)" by simp
      from cl d have cv: "\<And>x. x \<in> list.set (tconsts v) \<Longrightarrow> s_const C x \<noteq> None"
        unfolding closed_env_def by blast
      from r sA have r0: "\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M \<sigma> \<rho> (As ! j))" by simp
      from lo l d r0 have "foldl aapp (sem M \<sigma> \<rho> v) (map \<rho> xs) = sem M \<sigma> \<rho> t"
        unfolding lits_ok_def by blast
      then show "foldl aapp (sem M' \<sigma> \<rho> v) (map \<rho> xs) = sem M' \<sigma> \<rho> t"
        using same[OF cv] same[OF cT] by simp
    qed
    have F2: "\<forall>\<sigma> \<rho> u. (\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M' \<sigma> \<rho> (As ! j))) \<longrightarrow>
        u \<in> lit_reach C' t \<longrightarrow> node_ok C' M' \<sigma> \<rho> u"
    proof (intro allI impI)
      fix \<sigma> \<rho> u
      assume r: "\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M' \<sigma> \<rho> (As ! j))"
        and u': "u \<in> lit_reach C' t"
      from u' reach have u: "u \<in> lit_reach C t" by simp
      from r sA have r0: "\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M \<sigma> \<rho> (As ! j))" by simp
      from lo l r0 u have n: "node_ok C M \<sigma> \<rho> u" unfolding lits_ok_def by blast
      have cu: "\<And>x. x \<in> list.set (tconsts u) \<Longrightarrow> s_const C x \<noteq> None"
        using reach_consts[OF u] cT by blast
      show "node_ok C' M' \<sigma> \<rho> u"
        unfolding node_ok_def
      proof (intro allI impI)
        fix h bs c vs S np nf i
        assume sp: "tspine u = (h, bs)" and h: "tview h = VConst c vs" and ic': "is_ctor C' c"
          and s': "s_struct C' S = Some (c, np, nf)" and las: "length bs = np + nf" and i: "i < nf"
        from reach_head[OF u sp h] have ct': "c \<in> list.set (tconsts t)" .
        with icT ic' have icc: "is_ctor C c" by simp
        from st[OF s' cT[OF ct']] have s0: "s_struct C S = Some (c, np, nf)" .
        from n sp h icc s0 las i
        have e: "m_proj M S i (sem M \<sigma> \<rho> u) = sem M \<sigma> \<rho> (bs ! (np + i))" by (simp add: node_ok_def)
        have "bs ! (np + i) \<in> list.set bs" using las i by simp
        from lit_reach.arg[OF u sp h icc this] have "bs ! (np + i) \<in> lit_reach C t" .
        then have cb: "\<And>x. x \<in> list.set (tconsts (bs ! (np + i))) \<Longrightarrow> s_const C x \<noteq> None"
          using reach_consts cT by blast
        from e same[OF cu] same[OF cb] pr
        show "m_proj M' S i (sem M' \<sigma> \<rho> u) = sem M' \<sigma> \<rho> (bs ! (np + i))" by simp
      qed
    qed
    from d0 F1 F2 show "distinct xs \<and> length As = length xs \<and>
        (\<forall>ps v h \<sigma> \<rho>. s_defn C' D = Some (ps, v, h) \<longrightarrow>
           (\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M' \<sigma> \<rho> (As ! j))) \<longrightarrow>
           foldl aapp (sem M' \<sigma> \<rho> v) (map \<rho> xs) = sem M' \<sigma> \<rho> t) \<and>
        (\<forall>\<sigma> \<rho> u. (\<forall>j < length xs. \<rho> (xs ! j) \<in> elts (sem M' \<sigma> \<rho> (As ! j))) \<longrightarrow>
           u \<in> lit_reach C' t \<longrightarrow> node_ok C' M' \<sigma> \<rho> u)" by blast
  qed
qed

text \<open>Models that agree on the constants of a telescope agree on it.\<close>
lemma tele_agree:
  assumes "tele_closed C e n" "m_proj M = m_proj M'" "m_lit M = m_lit M'"
    and "\<And>x. s_const C x \<noteq> None \<Longrightarrow> m_const M x = m_const M' x"
  shows "tele_all (agree M \<sigma> \<rho> M' \<sigma> \<rho>) e n"
  using assms(1)
proof (rule tele_all_mono)
  fix A assume "\<forall>x \<in> list.set (econsts A). s_const C x \<noteq> None"
  with assms(4) have "\<And>c. c \<in> list.set (econsts A) \<Longrightarrow> m_const M c = m_const M' c" by blast
  from interp_cong[OF assms(2,3) this] show "agree M \<sigma> \<rho> M' \<sigma> \<rho> A"
    by (simp add: agree_def)
qed

text \<open>The conditions on structures carry over to a model that agrees on what is declared.\<close>
lemma structs_ok_agree:
  assumes so: "structs_ok M C" and cl: "closed_env C"
    and pr: "m_proj M' = m_proj M" and lit: "m_lit M' = m_lit M"
    and mc: "\<And>x. s_const C x \<noteq> None \<Longrightarrow> m_const M' x = m_const M x"
    and st: "s_struct C' = s_struct C"
    and sc: "\<And>x. s_const C x \<noteq> None \<Longrightarrow> s_const C' x = s_const C x"
  shows "structs_ok M' C'"
  unfolding structs_ok_def
proof (intro conjI allI impI)
  fix S i v
  from so pr show "m_proj M' S i v = projV i v" by (simp add: structs_ok_def)
next
  fix S ctor np nf
  assume "s_struct C' S = Some (ctor, np, nf)"
  with st have st0: "s_struct C S = Some (ctor, np, nf)" by simp
  from so st0 obtain ps cty where ct: "s_const C ctor = Some (ps, cty)"
    unfolding structs_ok_def by blast
  note D = structs_okD[OF so st0 ct]
  from cl st0 ct have S: "s_const C S \<noteq> None" and tc: "tele_closed C (Rep_tm cty) (np + nf)"
    unfolding closed_env_def by blast+
  have ag: "tele_all (agree M' \<sigma> \<rho> M \<sigma> \<rho>) (Rep_tm cty) (np + nf)" for \<sigma> \<rho>
    using tc pr lit mc by (rule tele_agree)
  show "\<exists>ps cty. s_const C' ctor = Some (ps, cty) \<and> np + nf \<le> arity (Rep_tm cty) \<and>
      (\<forall>us \<sigma> \<rho>. length us = length ps \<longrightarrow>
         (\<forall>pv. length pv = np \<longrightarrow> foldl aapp (m_const M' S (map (evalL \<sigma>) us)) pv \<noteq> 0 \<longrightarrow>
            foldl aapp (m_const M' S (map (evalL \<sigma>) us)) pv =
            structE M' (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (skip (Rep_tm cty) np) (rev pv) nf) \<and>
         (\<forall>vs. length vs = np + nf \<longrightarrow>
            rspine M' (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (Rep_tm cty) [] vs \<longrightarrow>
            foldl aapp (m_const M' ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs)))"
  proof (intro exI[of _ ps] exI[of _ cty] conjI allI impI)
    show "s_const C' ctor = Some (ps, cty)" using sc[of ctor] ct by simp
    show "np + nf \<le> arity (Rep_tm cty)" using D(1)[of "map Param ps"] by simp
  next
    fix \<sigma> \<rho> pv and us :: "level list"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params ps us p)"
    assume len: "length us = length ps" and pv: "length pv = np"
      and ne: "foldl aapp (m_const M' S (map (evalL \<sigma>) us)) pv \<noteq> 0"
    have "tele_all (agree M' ?\<sigma> \<rho> M ?\<sigma> \<rho>) (skip (Rep_tm cty) np) nf"
      using ag D(1)[OF len] by (intro tele_all_skip) auto
    from structE_cong[OF this] D(2)[OF len pv, of \<sigma> \<rho>] ne mc[OF S]
    show "foldl aapp (m_const M' S (map (evalL \<sigma>) us)) pv =
        structE M' ?\<sigma> \<rho> (skip (Rep_tm cty) np) (rev pv) nf" by simp
  next
    fix \<sigma> \<rho> vs and us :: "level list"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params ps us p)"
    assume len: "length us = length ps" and vs: "length vs = np + nf"
      and r: "rspine M' ?\<sigma> \<rho> (Rep_tm cty) [] vs"
    from ag[of ?\<sigma> \<rho>] vs have "tele_all (agree M' ?\<sigma> \<rho> M ?\<sigma> \<rho>) (Rep_tm cty) (length vs)" by simp
    from rspine_cong[OF this] r have "rspine M ?\<sigma> \<rho> (Rep_tm cty) [] vs" by simp
    from D(3)[OF len vs this] mc[of ctor] ct
    show "foldl aapp (m_const M' ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs)" by simp
  qed
qed

lemma base_declared: "base_env C \<Longrightarrow> b \<in> base_names \<Longrightarrow> s_const C b \<noteq> None"
  unfolding base_env_def has_type_def base_names_def
  by (simp only: insert_iff empty_iff simp_thms) (elim disjE conjE exE; simp)

theorem inv_step:
  assumes inv: "inv M C" and ok: "ok1 C (c, ps, ty, v, h)"
  shows "inv (add1 M (c, ps, ty, v, h)) (ext1 C (c, ps, ty, v, h))"
proof -
  let ?M = "add1 M (c, ps, ty, v, h)" and ?C = "ext1 C (c, ps, ty, v, h)"
  from inv have bv: "base_vals M" and be: "base_env C" and d: "defs_ok M C" and cl: "closed_env C"
    and so: "structs_ok M C" and no: "natops_ok M C"
    by (simp_all add: inv_def)
  from ok have new: "s_const C c = None"
    and cv: "\<And>x. x \<in> list.set (tconsts v) \<Longrightarrow> s_const C x \<noteq> None"
    and cty: "\<And>x. x \<in> list.set (tconsts ty) \<Longrightarrow> s_const C x \<noteq> None"
    and pv: "\<And>p. p \<in> list.set (tparams v) \<Longrightarrow> p \<in> list.set ps"
    and nv: "tnofv v" and vok: "s_value_ok C v ty"
    by (auto simp: ok1_def list_all_iff)
  from inv have sm: "smodel M C" by (rule inv_smodel)
  have nb: "c \<notin> base_names" using base_declared[OF be] new by blast
  have mc: "m_const ?M x = m_const M x" if "x \<noteq> c" for x using that by (simp add: add1_def)
  have mcc: "m_const ?M c ns = sem M (lvals ps ns) (\<lambda>_. 0) v" for ns by (simp add: add1_def)
  have sc: "s_const ?C x = s_const C x" if "x \<noteq> c" for x using that by (simp add: ext1_def)
  have scc: "s_const ?C c = Some (ps, ty)" by (simp add: ext1_def)
  have dm: "s_const ?C x \<noteq> None" if "s_const C x \<noteq> None" for x
    using that by (simp add: ext1_def)
  have sd: "s_defn ?C x = s_defn C x" if "x \<noteq> c" for x
    using that by (simp add: ext1_def split: option.splits)
  have dcase: "(x = c \<and> qs = ps \<and> w = v) \<or> (x \<noteq> c \<and> s_defn C x = Some (qs, w, k))"
    if a: "s_defn ?C x = Some (qs, w, k)" for x qs w k
  proof (cases "x = c")
    case True
    show ?thesis
    proof (cases h)
      case None
      with a True have "s_defn C c = Some (qs, w, k)" by (simp add: ext1_def)
      with cl new show ?thesis unfolding closed_env_def by blast
    next
      case (Some n)
      with a True show ?thesis by (simp add: ext1_def)
    qed
  next
    case False
    with a sd show ?thesis by simp
  qed
  have same: "sem ?M \<sigma> \<rho> t = sem M \<sigma> \<rho> t"
    if "\<And>x. x \<in> list.set (tconsts t) \<Longrightarrow> s_const C x \<noteq> None" for \<sigma> \<rho> t
  proof (rule sem_cong1)
    fix x assume "x \<in> list.set (tconsts t)"
    from that[OF this] new have "x \<noteq> c" by auto
    then show "m_const ?M x = m_const M x" by (rule mc)
  qed (simp_all add: add1_def)
  have val: "m_const ?M c (map (evalL \<sigma>) us) = sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> v"
    if len: "length us = length ps" for \<sigma> \<rho> and us :: "level list"
  proof -
    have "sem M (lvals ps (map (evalL \<sigma>) us)) (\<lambda>_. 0) v =
          sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> v"
    proof (rule sem_cong)
      fix p assume "p \<in> list.set (tparams v)"
      then have "p \<in> list.set ps" by (rule pv)
      with len show "lvals ps (map (evalL \<sigma>) us) p = evalL \<sigma> (inst_params ps us p)"
        by (rule lvals_inst)
    qed (simp_all add: nv)
    then show ?thesis by (simp add: mcc)
  qed

  from nb have ne: "c \<noteq> (Name STR ''Nat'')" "c \<noteq> (Name STR ''Nat.zero'')" "c \<noteq> (Name STR ''Nat.succ'')" "c \<noteq> (Name STR ''Nat.rec'')"
      "c \<noteq> (Name STR ''Eq'')" "c \<noteq> (Name STR ''Eq.refl'')" "c \<noteq> (Name STR ''Eq.rec'')"
    by (simp_all add: base_names_def)
  have bv': "base_vals ?M"
    using bv ne by (simp add: base_vals_def add1_def)

  have ht: "has_type ?C b qs e" if "has_type C b qs e" for b qs e
  proof -
    from that new have "b \<noteq> c" by (auto simp: has_type_def)
    with that sc show ?thesis by (simp add: has_type_def)
  qed
  have be': "base_env ?C"
    unfolding base_env_def
  proof (intro conjI ballI)
    fix b assume b: "b \<in> base_names"
    with nb have "b \<noteq> c" by auto
    with sd be b show "s_defn ?C b = None" by (simp add: base_env_def)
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
      with a sc have "s_const C x = Some (qs, \<tau>)" by simp
      with cl a show ?thesis unfolding closed_env_def by (intro dm) blast
    qed
  next
    fix x qs w k
    assume "s_defn ?C x = Some (qs, w, k)"
    from dcase[OF this] show "s_const ?C x \<noteq> None"
    proof
      assume "x = c \<and> qs = ps \<and> w = v"
      with scc show ?thesis by simp
    next
      assume "x \<noteq> c \<and> s_defn C x = Some (qs, w, k)"
      with cl show ?thesis unfolding closed_env_def by (intro dm) blast
    qed
  next
    fix x qs w k y
    assume "s_defn ?C x = Some (qs, w, k)" and y: "y \<in> list.set (tconsts w)"
    from dcase[OF this(1)] show "s_const ?C y \<noteq> None"
    proof
      assume "x = c \<and> qs = ps \<and> w = v"
      with y cv show ?thesis by (intro dm) auto
    next
      assume "x \<noteq> c \<and> s_defn C x = Some (qs, w, k)"
      with cl y show ?thesis unfolding closed_env_def by (intro dm) blast
    qed
  next
    fix S ctor np nf
    assume "s_struct ?C S = Some (ctor, np, nf)"
    then have "s_struct C S = Some (ctor, np, nf)" by (simp add: ext1_def)
    with cl show "s_const ?C S \<noteq> None" unfolding closed_env_def by (intro dm) blast
  next
    fix S ctor np nf qs cty
    assume "s_struct ?C S = Some (ctor, np, nf)" and ct: "s_const ?C ctor = Some (qs, cty)"
    then have st: "s_struct C S = Some (ctor, np, nf)" by (simp add: ext1_def)
    with so obtain qs' cty' where ct0: "s_const C ctor = Some (qs', cty')"
      unfolding structs_ok_def by blast
    with new have "ctor \<noteq> c" by auto
    with ct sc[of ctor] have "s_const C ctor = Some (qs, cty)" by simp
    with cl st have "tele_closed C (Rep_tm cty) (np + nf)" unfolding closed_env_def by blast
    then show "tele_closed ?C (Rep_tm cty) (np + nf)"
      by (rule tele_all_mono) (use dm in blast)
  qed

  have so': "structs_ok ?M ?C"
    using so cl
  proof (rule structs_ok_agree)
    fix x assume "s_const C x \<noteq> None"
    with new have "x \<noteq> c" by auto
    then show "m_const ?M x = m_const M x" "s_const ?C x = s_const C x" by (rule mc, rule sc)
  qed (simp_all add: add1_def ext1_def)

  have d': "defs_ok ?M ?C"
    unfolding defs_ok_def
  proof (intro conjI allI impI)
    fix x qs \<tau> \<sigma> \<rho> and us :: "level list"
    assume a: "s_const ?C x = Some (qs, \<tau>)" "x \<notin> base_names" "length us = length qs"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params qs us p)"
    show "m_const ?M x (map (evalL \<sigma>) us) \<in> elts (sem ?M ?\<sigma> \<rho> \<tau>)"
    proof (cases "x = c")
      case True
      with a scc have eq: "qs = ps" "\<tau> = ty" by simp_all
      from smodel.s_value_ok_sound[OF sm vok]
      have "sem M ?\<sigma> \<rho> v \<in> elts (sem M ?\<sigma> \<rho> ty)" .
      with val[of us \<sigma> \<rho>] a same[of ty ?\<sigma> \<rho>] cty True eq show ?thesis by simp
    next
      case False
      with a sc have x: "s_const C x = Some (qs, \<tau>)" by simp
      with cl a have "\<And>y. y \<in> list.set (tconsts \<tau>) \<Longrightarrow> s_const C y \<noteq> None"
        unfolding closed_env_def by blast
      from same[OF this] have "sem ?M ?\<sigma> \<rho> \<tau> = sem M ?\<sigma> \<rho> \<tau>" .
      moreover from d x a have "m_const M x (map (evalL \<sigma>) us) \<in> elts (sem M ?\<sigma> \<rho> \<tau>)"
        unfolding defs_ok_def by blast
      ultimately show ?thesis using mc[OF False] by simp
    qed
  next
    fix x qs w k \<sigma> \<rho> and us :: "level list"
    assume a: "s_defn ?C x = Some (qs, w, k)" and len: "length us = length qs"
    let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params qs us p)"
    from dcase[OF a] show "m_const ?M x (map (evalL \<sigma>) us) = sem ?M ?\<sigma> \<rho> w"
    proof
      assume eq: "x = c \<and> qs = ps \<and> w = v"
      with val[of us \<sigma> \<rho>] len same[of v ?\<sigma> \<rho>] cv show ?thesis by simp
    next
      assume b: "x \<noteq> c \<and> s_defn C x = Some (qs, w, k)"
      with cl have "\<And>y. y \<in> list.set (tconsts w) \<Longrightarrow> s_const C y \<noteq> None"
        unfolding closed_env_def by blast
      from same[OF this] have "sem ?M ?\<sigma> \<rho> w = sem M ?\<sigma> \<rho> w" .
      moreover from d b len have "m_const M x (map (evalL \<sigma>) us) = sem M ?\<sigma> \<rho> w"
        unfolding defs_ok_def by blast
      ultimately show ?thesis using b mc[of x] by simp
    qed
  qed
  have no': "natops_ok ?M ?C"
    by (rule natops_ok_agree[OF no])
      (use new in \<open>auto simp: add1_def ext1_def split: option.splits\<close>)
  from inv have lc: "lits_closed C" and lo: "lits_ok M C" by (simp_all add: inv_def)
  have dnc: "x \<noteq> c" if "s_defn C x \<noteq> None" for x
    using that cl new unfolding closed_env_def by fastforce
  have "s_litdef C c = None"
  proof (rule ccontr)
    assume "s_litdef C c \<noteq> None"
    with lc have "s_defn C c \<noteq> None" unfolding lits_closed_def by fastforce
    with dnc show False by blast
  qed
  then have sl: "s_litdef ?C = s_litdef C" by (auto simp: ext1_def)
  have lc': "lits_closed ?C"
    by (rule lits_closed_mono[OF lc sl]) (use dnc sd dm in \<open>auto simp: ext1_def\<close>)
  have lo': "lits_ok ?M ?C"
  proof (rule lits_ok_agree[OF lo lc cl _ _ _ sl])
    fix x assume "s_const C x \<noteq> None"
    with new have "x \<noteq> c" by auto
    then show "m_const ?M x = m_const M x" by (rule mc)
  qed (use dnc sd new in \<open>auto simp: add1_def ext1_def\<close>)
  from bv' be' d' cl' so' no' lc' lo' show ?thesis by (simp add: inv_def)
qed

section \<open>Adding a list of declarations\<close>

primrec ok_all :: "senv \<Rightarrow> ddecl list \<Rightarrow> bool" where
  "ok_all C [] = True"
| "ok_all C (d # ds) = (ok1 C d \<and> ok_all (ext1 C d) ds)"

theorem inv_all: "inv M C \<Longrightarrow> ok_all C ds \<Longrightarrow> inv (foldl add1 M ds) (foldl ext1 C ds)"
proof (induction ds arbitrary: M C)
  case (Cons d ds)
  obtain c ps ty v h where d: "d = (c, ps, ty, v, h)" by (cases d)
  from Cons.prems inv_step[of M C c ps ty v h] have "inv (add1 M d) (ext1 C d)" by (simp add: d)
  with Cons show ?case by simp
qed simp

end

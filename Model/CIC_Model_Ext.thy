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
       s_defn := (case h of Some n \<Rightarrow> (s_defn C)(c \<mapsto> (ps, v, n)) | None \<Rightarrow> s_defn C)\<rparr>)"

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

definition inv :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "inv M C \<equiv> base_vals M \<and> base_env C \<and> defs_ok M C \<and> closed_env C \<and> structs_ok M C \<and>
     natops_ok M C"

lemma inv_smodel: "inv M C \<Longrightarrow> smodel M C"
  unfolding inv_def by (blast intro: smodel_base structs_projs)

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
  from bv' be' d' cl' so' no' show ?thesis by (simp add: inv_def)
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

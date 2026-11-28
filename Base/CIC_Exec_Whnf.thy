theory CIC_Exec_Whnf
  imports CIC_Exec
begin

text \<open>Soundness of weak head normalisation: a result is reached by head reduction.\<close>

lemma strip_app_aux_mkApps: "strip_app_aux e as = (h, bs) \<Longrightarrow> mkApps e as = mkApps h bs"
  by (induction e as rule: strip_app_aux.induct) auto

lemma strip_app_mkApps: "strip_app e = (h, as) \<Longrightarrow> e = mkApps h as"
  using strip_app_aux_mkApps[of e "[]" h as] by (simp add: strip_app_def)

lemma steps_mkApps: "steps E f f' \<Longrightarrow> steps E (mkApps f as) (mkApps f' as)"
  by (induction as arbitrary: f f') (auto intro: S_app)

lemma env_of_simps [simp]:
  "constants (env_of C) = c_const C"
  "structs (env_of C) = c_struct C"
  "strict (env_of C) = c_strict C"
  by (simp_all add: env_of_def)

lemma env_of_defn_rule:
  "c_defn C c = Some (ps, v, h) \<Longrightarrow> (ps, 0, Const c (map level.Param ps), v) \<in> rules (env_of C)"
  by (auto simp: env_of_def)

lemma env_of_rec_rule:
  "c_rule C (r, k) = Some (ps, n, lhs, rhs, ni, nc) \<Longrightarrow> (ps, n, lhs, rhs) \<in> rules (env_of C)"
  by (fastforce simp: env_of_def)

lemma proj_step_sound:
  assumes "proj_step C S i s = Some r"
  shows "steps (env_of C) (Proj S i s) r"
proof (cases "\<exists>l. s = Lit l")
  case True
  with assms show ?thesis
    by (auto simp: proj_step_def intro: S_proj_lit)
next
  case False
  obtain h as where sa: "strip_app s = (h, as)" by force
  from False assms have eq: "(case strip_app s of
        (Const c us, as) \<Rightarrow> (case c_struct C S of
            Some (ctor, np, nf) \<Rightarrow>
              if c = ctor \<and> length as = np + nf \<and> i < nf then Some (as ! (np + i)) else None
          | None \<Rightarrow> None)
      | _ \<Rightarrow> None) = Some r"
    by (cases s) (auto simp: proj_step_def)
  from eq sa obtain c us where h: "h = Const c us"
    by (cases h) auto
  from eq sa h obtain np nf where st: "c_struct C S = Some (c, np, nf)"
    and len: "length as = np + nf" and i: "i < nf" and r: "as ! (np + i) = r"
    by (auto split: option.splits if_splits)
  from strip_app_mkApps[OF sa] h have "mkApps (Const c us) as = s" by simp
  from S_proj[of "env_of C", OF _ this len i r] st show ?thesis by simp
qed

lemma unfold_def_sound:
  assumes "unfold_def C e = Some e'"
  shows "steps (env_of C) e e'"
proof -
  obtain h as where sa: "strip_app e = (h, as)" by force
  from assms sa obtain c us where h: "h = Const c us"
    by (cases h) (auto simp: unfold_def_def)
  from assms sa h obtain ps v ht where d: "c_defn C c = Some (ps, v, ht)"
    and len: "length us = length ps" and dist: "distinct ps"
    and e': "e' = mkApps (instLE ps us v) as"
    by (auto simp: unfold_def_def split: option.splits if_splits)
  from S_delta[OF env_of_defn_rule[OF d] dist len refl]
  have "steps (env_of C) (Const c us) (instLE ps us v)" .
  from steps_mkApps[OF this, of as] strip_app_mkApps[OF sa] h e' show ?thesis by simp
qed

lemma iota_step_sound:
  assumes iota: "iota_step C nrm t = Some (Some r)"
    and nrm: "\<And>e e'. nrm e = Some e' \<Longrightarrow> steps (env_of C) e e'"
  shows "steps (env_of C) t r"
proof -
  let ?E = "env_of C"
  obtain h as where sa: "strip_app t = (h, as)" by force
  from iota sa obtain c us where h: "h = Const c us"
    by (cases h) (auto simp: iota_step_def)
  from iota sa h obtain m where m: "c_strict C c = Some m" and len: "length as = Suc m"
    by (auto simp: iota_step_def split: option.splits if_splits)
  from iota sa h m len obtain mj where mj: "nrm (as ! m) = Some mj"
    by (auto simp: iota_step_def split: option.splits)
  define mj' where "mj' = (case mj of Lit l \<Rightarrow> lit_unfold l | _ \<Rightarrow> mj)"
  obtain h2 cargs where s2: "strip_app mj' = (h2, cargs)" by force
  from iota have eq: "(case h2 of
        Const k cus \<Rightarrow> (case c_rule C (c, k) of
            Some (ps, n, lhs, rhs, ni, nc) \<Rightarrow>
              let vars = rev (take (m - ni) as @ drop nc cargs)
                           @ drop (m - ni) (take m as) @ take nc cargs;
                  us' = us @ cus
              in if length us' = length ps \<and> length vars = n \<and>
                    inst_rule ps us' vars lhs = mkApps (Const c us) (as[m := mj'])
                 then Some (inst_rule ps us' vars rhs) else None
          | None \<Rightarrow> None)
      | _ \<Rightarrow> None) = Some r"
    unfolding iota_step_def sa h using m len mj s2
    by (simp add: Let_def mj'_def[symmetric])
  from eq obtain k cus where h2: "h2 = Const k cus"
    by (cases h2) auto
  from eq h2 obtain ps n lhs rhs ni nc where rule: "c_rule C (c, k) = Some (ps, n, lhs, rhs, ni, nc)"
    by (auto split: option.splits)
  define vars where "vars = rev (take (m - ni) as @ drop nc cargs)
                           @ drop (m - ni) (take m as) @ take nc cargs"
  from eq h2 rule have lus: "length (us @ cus) = length ps" and lvars: "length vars = n"
    and lhs: "inst_rule ps (us @ cus) vars lhs = mkApps (Const c us) (as[m := mj'])"
    and r: "inst_rule ps (us @ cus) vars rhs = r"
    by (auto simp: Let_def vars_def split: if_splits)
  have t: "mkApps (Const c us) as = t"
    using strip_app_mkApps[OF sa] h by simp
  have lt: "m < length as" using len by simp
  have strict: "strict ?E c = Some m" using m by simp
  \<comment> \<open>the major premise in weak head normal form\<close>
  have s1: "steps ?E t (mkApps (Const c us) (as[m := mj]))"
    by (rule S_major[OF strict nrm[OF mj] t lt refl refl])
  \<comment> \<open>a literal as its constructor form\<close>
  have s2: "steps ?E (mkApps (Const c us) (as[m := mj])) (mkApps (Const c us) (as[m := mj']))"
  proof (cases "\<exists>l. mj = Lit l")
    case True
    then obtain l where l: "mj = Lit l" by blast
    then have mj': "mj' = lit_unfold l" by (simp add: mj'_def)
    show ?thesis
      by (rule S_major_lit[OF strict refl, where l = l]) (use lt l mj' in auto)
  next
    case False
    then have "mj' = mj" by (cases mj) (auto simp: mj'_def)
    then show ?thesis by (simp add: S_refl)
  qed
  have s3: "steps ?E (mkApps (Const c us) (as[m := mj'])) r"
    by (rule S_rule[OF env_of_rec_rule[OF rule] lus lvars lhs r])
  from s1 s2 s3 show ?thesis by (blast intro: S_trans)
qed

lemma whnf_step_sound:
  assumes W: "whnf_sound (env_of C) W"
  shows "whnf_sound (env_of C) \<lparr>w_core = w_core_step C W, w_full = w_full_step C W\<rparr>"
proof -
  let ?E = "env_of C"
  from W have core: "\<And>e e'. w_core W e = Some e' \<Longrightarrow> steps ?E e e'"
    and full: "\<And>e e'. w_full W e = Some e' \<Longrightarrow> steps ?E e e'"
    by (auto simp: whnf_sound_def)
  have c: "steps ?E e e'" if "w_core_step C W e = Some e'" for e e'
  proof (cases e)
    case (App f a)
    with that obtain f' where f': "w_core W f = Some f'"
      by (auto simp: w_core_step_def split: option.splits)
    have sf: "steps ?E (App f a) (App f' a)" by (rule S_app[OF core[OF f']])
    show ?thesis
    proof (cases "\<exists>A b. f' = Lam A b")
      case True
      then obtain A b where lam: "f' = Lam A b" by blast
      with that App f' have "w_core W (inst0 b a) = Some e'"
        by (simp add: w_core_step_def)
      from core[OF this] S_beta[OF refl, of ?E A b a] sf lam App show ?thesis
        by (blast intro: S_trans)
    next
      case False
      with that App f' have eq: "(case iota_step C (w_full W) (App f' a) of
              None \<Rightarrow> None
            | Some None \<Rightarrow> Some (App f' a)
            | Some (Some r) \<Rightarrow> w_core W r) = Some e'"
        by (cases f') (auto simp: w_core_step_def)
      show ?thesis
      proof (cases "iota_step C (w_full W) (App f' a)")
        case None
        with eq show ?thesis by simp
      next
        case (Some o1)
        show ?thesis
        proof (cases o1)
          case None
          with eq Some have "e' = App f' a" by simp
          with sf App show ?thesis by simp
        next
          case (Some r)
          with eq \<open>iota_step C (w_full W) (App f' a) = Some o1\<close>
          have i: "iota_step C (w_full W) (App f' a) = Some (Some r)" and r: "w_core W r = Some e'"
            by auto
          from iota_step_sound[OF i full] core[OF r] sf App show ?thesis
            by (blast intro: S_trans)
        qed
      qed
    qed
  next
    case (LetE A v b nd)
    with that have "w_core W (inst0 b v) = Some e'" by (simp add: w_core_step_def)
    from core[OF this] S_zeta[OF refl, of ?E A v b nd] LetE show ?thesis
      by (blast intro: S_trans)
  next
    case (Proj S i s)
    with that obtain s' where s': "w_full W s = Some s'"
      by (auto simp: w_core_step_def split: option.splits)
    have sp: "steps ?E (Proj S i s) (Proj S i s')" by (rule S_proj_arg[OF full[OF s']])
    show ?thesis
    proof (cases "proj_step C S i s'")
      case None
      with that Proj s' have "e' = Proj S i s'" by (simp add: w_core_step_def)
      with sp Proj show ?thesis by simp
    next
      case (Some r)
      with that Proj s' have "w_core W r = Some e'" by (simp add: w_core_step_def)
      from core[OF this] proj_step_sound[OF Some] sp Proj show ?thesis
        by (blast intro: S_trans)
    qed
  qed (use that in \<open>auto simp: w_core_step_def S_refl\<close>)
  have f: "steps ?E e e'" if "w_full_step C W e = Some e'" for e e'
  proof -
    from that obtain e1 where e1: "w_core W e = Some e1"
      by (auto simp: w_full_step_def split: option.splits)
    show ?thesis
    proof (cases "unfold_def C e1")
      case None
      with that e1 have "e' = e1" by (simp add: w_full_step_def)
      with core[OF e1] show ?thesis by simp
    next
      case (Some e2)
      with that e1 have "w_full W e2 = Some e'" by (simp add: w_full_step_def)
      from full[OF this] unfold_def_sound[OF Some] core[OF e1] show ?thesis
        by (blast intro: S_trans)
    qed
  qed
  from c f show ?thesis by (simp add: whnf_sound_def)
qed

theorem whnf_fuel_sound: "whnf_sound (env_of C) (whnf_fuel n C)"
proof (induction n)
  case 0
  show ?case by (simp add: whnf_sound_def)
next
  case (Suc n)
  from whnf_step_sound[OF Suc] show ?case by (simp add: Let_def)
qed

end

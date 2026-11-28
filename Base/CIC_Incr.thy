theory CIC_Incr
  imports CIC_Verified
begin

text \<open>
  Checking an environment in order: every declaration is checked against the declarations
  before it, so that nothing can depend on itself or on something later.
\<close>

section \<open>Typing is preserved when the environment grows\<close>

lemma env_le_constants: "env_le E E' \<Longrightarrow> constants E c = Some x \<Longrightarrow> constants E' c = Some x"
  and env_le_structs: "env_le E E' \<Longrightarrow> structs E S = Some y \<Longrightarrow> structs E' S = Some y"
  and env_le_rules: "env_le E E' \<Longrightarrow> r \<in> rules E \<Longrightarrow> r \<in> rules E'"
  by (metis domI env_le_def map_le_def, metis domI env_le_def map_le_def, 
      auto simp: env_le_def)

lemma env_mono:
  assumes "env_le E E'"
  shows "E;\<Gamma> \<turnstile> e : \<tau> \<Longrightarrow> E';\<Gamma> \<turnstile> e : \<tau>"
    and "E;\<Gamma> \<turnstile> a \<equiv> b : \<tau> \<Longrightarrow> E';\<Gamma> \<turnstile> a \<equiv> b : \<tau>"
  by (induction rule: typed_defeq.inducts)
     (auto intro: typed_defeq.intros simp del: fun_upd_apply foldl_append
        dest!: env_le_constants[OF assms] env_le_structs[OF assms] env_le_rules[OF assms])

section \<open>The part of an environment that belongs to a set of names\<close>

definition restrict_cenv :: "name set \<Rightarrow> cenv \<Rightarrow> cenv" where
  "restrict_cenv S C \<equiv> \<lparr>
     c_const = (\<lambda>c. if c \<in> S then c_const C c else None),
     c_defn = (\<lambda>c. if c \<in> S then c_defn C c else None),
     c_rule = (\<lambda>(r, k). if r \<in> S then c_rule C (r, k) else None),
     c_struct = (\<lambda>c. if c \<in> S then c_struct C c else None),
     c_strict = (\<lambda>c. if c \<in> S then c_strict C c else None),
     c_krec = (\<lambda>c. if c \<in> S then c_krec C c else None)\<rparr>"

lemma restrict_cenv_le: "env_le (env_of (restrict_cenv S C)) (env_of C)"
  unfolding env_le_def env_of_def restrict_cenv_def map_le_def
  by (auto split: if_splits)

section \<open>Checking in order\<close>

text \<open>
  Declarations come in groups. An inductive type with its constructors and recursors (or the
  quotient constants) is one group whose members may refer to each other; such a group is
  checked in the environment that includes it. Any other declaration is a group of its own and
  is checked in the environment before it. Names must be new.
\<close>
type_synonym decl_group = "bool \<times> decl list"

fun check_groups :: "cenv \<Rightarrow> name set \<Rightarrow> decl_group list \<Rightarrow> bool" where
  "check_groups C S [] = True"
| "check_groups C S ((self, ds) # gs) =
     (let S' = S \<union> set (map fst ds) in
      distinct (map fst ds) \<and> (\<forall>d \<in> set ds. fst d \<notin> S) \<and>
      (\<forall>d \<in> set ds. decl_ok (restrict_cenv (if self then S' else S) C) d) \<and>
      check_groups C S' gs)"

text \<open>
  If the check succeeds, every declaration is typed in the full environment. The assumed
  metatheory is needed for each part of the environment that a declaration was checked in.
\<close>
lemma check_groups_decl:
  "check_groups C S0 gs \<Longrightarrow> (self, ds) \<in> set gs \<Longrightarrow> d \<in> set ds \<Longrightarrow> 
   \<exists>S. decl_ok (restrict_cenv S C) d"
proof (induction gs arbitrary: S0)
  case Nil
  then show ?case by simp
next
  case (Cons g gs)
  obtain self' ds' where g: "g = (self', ds')" by (cases g)
  show ?case
  proof (cases "(self, ds) = g")
    case True
    with Cons.prems g have "\<forall>d \<in> set ds. 
        decl_ok (restrict_cenv (if self then S0 \<union> set (map fst ds) else S0) C) d"
      by (auto simp: Let_def)
    with Cons.prems(3) show ?thesis by blast
  next
    case False
    with Cons.prems g have "check_groups C (S0 \<union> set (map fst ds')) gs" "(self, ds) \<in> set gs"
      by (auto simp: Let_def)
    from Cons.IH[OF this Cons.prems(3)] show ?thesis .
  qed
qed

theorem check_groups_sound:
  assumes wb: "\<And>S. well_behaved (env_of (restrict_cenv S C))"
    and ok: "check_groups C S0 gs"
    and mem: "(self, ds) \<in> set gs" "(nm, ty, v) \<in> set ds"
  shows "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
    and "v = Some val \<Longrightarrow> env_of C;Map.empty \<turnstile> val : ty"
proof -
  from check_groups_decl[OF ok mem] obtain S where "decl_ok (restrict_cenv S C) (nm, ty, v)"
    by blast
  then have ty: "check_type_lim (restrict_cenv S C) ty"
    and v: "case v of None \<Rightarrow> True | Some val \<Rightarrow> check_value_lim (restrict_cenv S C) val ty"
    by (auto simp: decl_ok_def)
  note le = restrict_cenv_le[of S C]
  from check_type_lim_sound[OF wb ty] env_mono(1)[OF le]
  show "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
    by blast
  show "env_of C;Map.empty \<turnstile> val : ty" if "v = Some val"
    using v that check_value_lim_sound[OF wb, of S val ty] env_mono(1)[OF le]
    by auto
qed

end

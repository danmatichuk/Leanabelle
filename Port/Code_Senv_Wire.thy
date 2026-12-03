theory Code_Senv_Wire
  imports CIC_Wire "HOL-Library.RBT_Mapping"
begin

text \<open>
  Environments in generated code.

  The tables of an environment (\<open>senv\<close>) are functions, and an environment is extended by
  updating them; as generated code that is one closure for every declaration, and looking up a
  constant goes through all of them. Besides, an environment that is defined from the entries
  of a long chain is built anew in every evaluation.

  Here an environment has a base in a form that can be kept as compiled code (\<open>wenv\<close>: search
  trees with literals as keys, and entries over the types of \<open>CIC_Wire\<close>, converted when they
  are looked up), and on top of that search trees for what is added during an evaluation
  (\<open>Senv\<close>, a constructor for code only). The functions that make and extend environments are
  given equations for that representation. An environment of a chain is its base alone
  (\<open>senv_of_wenv\<close>, with \<open>wenv_exts\<close> for extending it by entries), and the base is compiled once.

  Nothing changes in the logic; this theory is for whoever evaluates with large environments
  (the module chain), and need not be imported otherwise.
\<close>

section \<open>Environments over the wire types\<close>

type_synonym 'v wtab = "(String.literal, 'v) RBT_Impl.rbt"

text \<open>What a constant is for the operations on numbers, with the name as a literal.\<close>
datatype wnatfn = WOp natop | WEqn String.literal

fun natfn_of_w :: "wnatfn \<Rightarrow> natfn" where
  "natfn_of_w (WOp opn) = FOp opn"
| "natfn_of_w (WEqn E) = FEqn (Name E)"

datatype wenv = WEnv
  (w_const: "(String.literal list \<times> wexpr) wtab")
  (w_defn: "(String.literal list \<times> wexpr \<times> integer \<times> bool) wtab")
  (w_struct: "(String.literal \<times> integer \<times> integer) wtab")
  (w_natop: "wnatfn wtab")
  (w_rule: "(integer \<times> (String.literal \<times> integer \<times> String.literal) list) wtab")

definition wenv_ok :: "wenv \<Rightarrow> bool" where
  "wenv_ok W \<longleftrightarrow> is_rbt (w_const W) \<and> is_rbt (w_defn W) \<and> is_rbt (w_struct W) \<and>
     is_rbt (w_natop W) \<and> is_rbt (w_rule W)"

definition wrule_of ::
  "integer \<times> (String.literal \<times> integer \<times> String.literal) list \<Rightarrow> nat \<times> (name \<times> nat \<times> name) list" where
  "wrule_of x = (case x of (k, rs) \<Rightarrow>
     (nat_of_integer k, map (\<lambda>(c, np, E). (Name c, nat_of_integer np, Name E)) rs))"

text \<open>
  A definition, and whether it is recorded as a structure built from its parameters
  (\<open>s_litdef\<close>): what is recorded is computed from it when it is looked up.
\<close>
definition defn_of_w :: "String.literal list \<times> wexpr \<times> integer \<times> bool \<Rightarrow> name list \<times> tm \<times> nat" where
  "defn_of_w x = (case x of (ps, v, k, b) \<Rightarrow> (map Name ps, tm_of_w v, nat_of_integer k))"

definition litdef_of_w ::
  "String.literal list \<times> wexpr \<times> integer \<times> bool \<Rightarrow> (fvarId list \<times> tm list \<times> tm) option" where
  "litdef_of_w x = (case x of (ps, v, k, b) \<Rightarrow> if b then lit_data (tm_of_w v) else None)"

text \<open>The environment that it stands for.\<close>
definition senv_of_wenv :: "wenv \<Rightarrow> senv" where
  "senv_of_wenv W = \<lparr>
     s_const = (\<lambda>x. map_option (\<lambda>(ps, ty). (map Name ps, tm_of_w ty))
       (rbt_lookup (w_const W) (name_lit x))),
     s_defn = (\<lambda>x. map_option defn_of_w (rbt_lookup (w_defn W) (name_lit x))),
     s_struct = (\<lambda>x. map_option (\<lambda>(ctor, np, nf). (Name ctor, nat_of_integer np, nat_of_integer nf))
       (rbt_lookup (w_struct W) (name_lit x))),
     s_natop = (\<lambda>x. map_option natfn_of_w (rbt_lookup (w_natop W) (name_lit x))),
     s_rule = (\<lambda>x. map_option wrule_of (rbt_lookup (w_rule W) (name_lit x))),
     s_litdef = (\<lambda>x. Option.bind (rbt_lookup (w_defn W) (name_lit x)) litdef_of_w)\<rparr>"

text \<open>Extending it by an entry, as \<open>ext_entry\<close> does with the entry that it stands for.\<close>
fun wenv_ext :: "wenv \<Rightarrow> wentry \<Rightarrow> wenv" where
  "wenv_ext (WEnv c d s n r) (WDef cn ps ty v h) =
     WEnv (rbt_insert cn (ps, ty) c)
       (case h of
          Some k \<Rightarrow> rbt_insert cn (ps, v, k, False) d
        | None \<Rightarrow> (case rbt_lookup d cn of
            Some (ps', v', k', b) \<Rightarrow> rbt_insert cn (ps', v', k', False) d
          | None \<Rightarrow> d)) s n r"
| "wenv_ext (WEnv c d s n r) (WStruct S ctor ps tyS cty np nf) =
     WEnv (rbt_insert ctor (ps, cty) (rbt_insert S (ps, tyS) c)) d
       (rbt_insert S (ctor, np, nf) s) n r"
| "wenv_ext (WEnv c d s n r) (WThm cn ps ty) = WEnv (rbt_insert cn (ps, ty) c) d s n r"
| "wenv_ext (WEnv c d s n r) (WRule R k cn np E) =
     (let rs = (case rbt_lookup r R of
            Some (k', rs) \<Rightarrow> if nat_of_integer k' = nat_of_integer k then rs else [] | None \<Rightarrow> []);
          old = (case rbt_lookup r cn of Some x \<Rightarrow> x | None \<Rightarrow> (0, []))
      in WEnv c d s n (rbt_insert R (k, (cn, np, E) # rs) (rbt_insert cn old r)))"
| "wenv_ext (WEnv c d s n r) (WLitDef D) =
     (case rbt_lookup d D of
        Some (ps, v, k, b) \<Rightarrow> WEnv c (rbt_insert D (ps, v, k, True) d) s n r
      | None \<Rightarrow> WEnv c d s n r)"

fun wenv_natop :: "wenv \<Rightarrow> String.literal \<Rightarrow> wnatfn \<Rightarrow> wenv" where
  "wenv_natop (WEnv c d s n r) cn opn = WEnv c d s (rbt_insert cn opn n) r"

lemma name_eq_lit: "(x = Name l) = (name_lit x = l)" "(Name l = x) = (name_lit x = l)"
  by (metis Name_name_lit name_lit_Name)+

lemma wenv_ext_ok: "wenv_ok W \<Longrightarrow> wenv_ok (wenv_ext W w)"
  by (cases W; cases w) (auto simp: wenv_ok_def Let_def split: option.splits)

lemma wenv_ext_sound:
  assumes "wenv_ok W"
  shows "senv_of_wenv (wenv_ext W w) = ext_entry (senv_of_wenv W) (entry_of_w w)"
proof (cases W)
  case (WEnv c d s n r)
  with assms have ok: "is_rbt c" "is_rbt d" "is_rbt s" "is_rbt n" "is_rbt r"
    by (simp_all add: wenv_ok_def)
  show ?thesis
  proof (cases w)
    case (WDef cn ps ty v h)
    with WEnv ok show ?thesis
      by (auto simp: senv_of_wenv_def ext1_def rbt_lookup_rbt_insert fun_eq_iff name_eq_lit
          defn_of_w_def litdef_of_w_def split: option.splits)
  next
    case (WStruct S ctor ps tyS cty np nf)
    with WEnv ok show ?thesis
      by (auto simp: senv_of_wenv_def ext_struct_def rbt_lookup_rbt_insert fun_eq_iff name_eq_lit)
  next
    case (WThm cn ps ty)
    with WEnv ok show ?thesis
      by (auto simp: senv_of_wenv_def ext_ax_def rbt_lookup_rbt_insert fun_eq_iff name_eq_lit)
  next
    case (WRule R k cn np E)
    with WEnv ok show ?thesis
      by (auto simp: senv_of_wenv_def ext_rule_def rbt_lookup_rbt_insert fun_eq_iff name_eq_lit
          Let_def wrule_of_def split: option.splits)
  next
    case (WLitDef D)
    with WEnv ok show ?thesis
      by (auto simp: senv_of_wenv_def ext_lit_def lit_entry_def rbt_lookup_rbt_insert fun_eq_iff
          name_eq_lit defn_of_w_def litdef_of_w_def split: option.splits)
  qed
qed

text \<open>What the loader uses for a link: its environment is the one of the extended base.\<close>
lemma wenv_exts:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (foldl wenv_ext W ws) \<and>
   foldl ext_entry E (map entry_of_w ws) = senv_of_wenv (foldl wenv_ext W ws)"
proof (induction ws arbitrary: W E)
  case Nil
  then show ?case by simp
next
  case (Cons a ws)
  from Cons.IH[OF wenv_ext_ok[OF Cons.prems(1)] refl, of a]
    wenv_ext_sound[OF Cons.prems(1), of a] Cons.prems(2)
  show ?case by simp
qed

lemma wenv_ax:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (wenv_ext W (WThm c ps ty)) \<and>
   ext_ax E (Name c, map Name ps, tm_of_w ty) = senv_of_wenv (wenv_ext W (WThm c ps ty))"
  using wenv_ext_sound[of W "WThm c ps ty"] by (simp add: wenv_ext_ok)

lemma wenv_natop_sound:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (wenv_natop W cn opn) \<and>
   ext_natop E (Name cn) (natfn_of_w opn) = senv_of_wenv (wenv_natop W cn opn)"
  by (cases W)
    (auto simp: wenv_ok_def senv_of_wenv_def ext_natop_def rbt_lookup_rbt_insert fun_eq_iff
      name_eq_lit)

section \<open>The representation in code\<close>

text \<open>
  A constant of the base is converted from its wire form when it is looked up. The checker looks
  up the type of a constant whenever it infers one, and the value of a definition whenever it
  unfolds it, many times for the same constant; so the conversions are cached, by name, in two
  tables of the environment (\<open>smemo\<close>, \<open>CIC_SRun\<close>). The tables are made where the environment is
  (\<open>senv_of_wenv\<close>), which is in every evaluation of the checker, and are not kept beyond it.
\<close>
type_synonym 'v conv_tab = "(String.literal, 'v option) smemo_tab"

type_synonym litdef = "fvarId list \<times> tm list \<times> tm"

definition Senv ::
  "wenv \<Rightarrow> (name list \<times> tm) conv_tab \<Rightarrow> (name list \<times> tm \<times> nat) conv_tab \<Rightarrow> litdef conv_tab \<Rightarrow>
   (String.literal, name list \<times> tm) mapping \<Rightarrow>
   (String.literal, name list \<times> tm \<times> nat) mapping \<Rightarrow>
   (String.literal, name \<times> nat \<times> nat) mapping \<Rightarrow> (String.literal, natfn) mapping \<Rightarrow>
   (String.literal, nat \<times> (name \<times> nat \<times> name) list) mapping \<Rightarrow>
   (String.literal, litdef option) mapping \<Rightarrow> 'z \<Rightarrow> 'z senv_scheme" where
  "Senv W Kc Kd Kl c d s n r l z = \<lparr>
     s_const = (\<lambda>x. case Mapping.lookup c (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_const (senv_of_wenv W) x),
     s_defn = (\<lambda>x. case Mapping.lookup d (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_defn (senv_of_wenv W) x),
     s_struct = (\<lambda>x. case Mapping.lookup s (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_struct (senv_of_wenv W) x),
     s_natop = (\<lambda>x. case Mapping.lookup n (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_natop (senv_of_wenv W) x),
     s_rule = (\<lambda>x. case Mapping.lookup r (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_rule (senv_of_wenv W) x),
     s_litdef = (\<lambda>x. case Mapping.lookup l (name_lit x) of
        Some v \<Rightarrow> v | None \<Rightarrow> s_litdef (senv_of_wenv W) x), \<dots> = z\<rparr>"

code_datatype Senv

lemma Senv_sel [code]:
  "s_const (Senv W Kc Kd Kl c d s n r l z) x = (case Mapping.lookup c (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> smemo Kc (hash_wlit (name_lit x))
       (\<lambda>l. map_option (\<lambda>(ps, ty). (map Name ps, tm_of_w ty)) (rbt_lookup (w_const W) l))
       (name_lit x))"
  "s_defn (Senv W Kc Kd Kl c d s n r l z) x = (case Mapping.lookup d (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> smemo Kd (hash_wlit (name_lit x))
       (\<lambda>lt. map_option defn_of_w (rbt_lookup (w_defn W) lt))
       (name_lit x))"
  "s_struct (Senv W Kc Kd Kl c d s n r l z) x = (case Mapping.lookup s (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> map_option (\<lambda>(ctor, np, nf). (Name ctor, nat_of_integer np, nat_of_integer nf))
       (rbt_lookup (w_struct W) (name_lit x)))"
  "s_natop (Senv W Kc Kd Kl c d s n r l z) x = (case Mapping.lookup n (name_lit x) of
     Some v \<Rightarrow> Some v | None \<Rightarrow> map_option natfn_of_w (rbt_lookup (w_natop W) (name_lit x)))"
  "s_rule (Senv W Kc Kd Kl c d s n r l z) x = (case Mapping.lookup r (name_lit x) of
     Some v \<Rightarrow> Some v | None \<Rightarrow> map_option wrule_of (rbt_lookup (w_rule W) (name_lit x)))"
  "s_litdef (Senv W Kc Kd Kl c d s n r l z) x = (case Mapping.lookup l (name_lit x) of
     Some v \<Rightarrow> v
   | None \<Rightarrow> smemo Kl (hash_wlit (name_lit x))
       (\<lambda>lt. Option.bind (rbt_lookup (w_defn W) lt) litdef_of_w) (name_lit x))"
  by (auto simp: Senv_def senv_of_wenv_def smemo_def split: option.splits)

lemma senv_of_wenv_Senv:
  "senv_of_wenv W = Senv W SMemo_Tab SMemo_Tab SMemo_Tab Mapping.empty Mapping.empty Mapping.empty Mapping.empty Mapping.empty Mapping.empty ()"
  by (simp add: Senv_def)

text \<open>The code equation of an environment with a compiled base.\<close>
lemma senv_code:
  "E = senv_of_wenv W \<Longrightarrow>
   E = Senv W SMemo_Tab SMemo_Tab SMemo_Tab Mapping.empty Mapping.empty Mapping.empty Mapping.empty Mapping.empty Mapping.empty ()"
  by (simp add: senv_of_wenv_Senv)

lemma upd_lookup:
  "(\<lambda>x. case Mapping.lookup (Mapping.update (name_lit k) v m) (name_lit x) of
       Some v \<Rightarrow> Some v | None \<Rightarrow> f x) =
   (\<lambda>x. case Mapping.lookup m (name_lit x) of Some v \<Rightarrow> Some v | None \<Rightarrow> f x)(k \<mapsto> v)"
  by (rule HOL.ext) (simp add: lookup_update' name_eq_iff)

lemma ext1_Senv [code]:
  "ext1 (Senv W Kc Kd Kl c d s n r l z) dd = (case dd of (cn, ps, ty, v, h) \<Rightarrow>
     Senv W Kc Kd Kl (Mapping.update (name_lit cn) (ps, ty) c)
       (case h of Some k \<Rightarrow> Mapping.update (name_lit cn) (ps, v, k) d | None \<Rightarrow> d) s n r
       (Mapping.update (name_lit cn) None l) z)"
  by (auto simp: ext1_def Senv_def upd_lookup lookup_update' name_eq_iff fun_eq_iff split: prod.splits option.splits)

lemma ext_struct_Senv [code]:
  "ext_struct (Senv W Kc Kd Kl c d s n r l z) dd = (case dd of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     Senv W Kc Kd Kl (Mapping.update (name_lit ctor) (ps, cty) (Mapping.update (name_lit S) (ps, tyS) c)) d
       (Mapping.update (name_lit S) (ctor, np, nf) s) n r l z)"
  by (auto simp: ext_struct_def Senv_def upd_lookup split: prod.splits)

lemma ext_ax_Senv [code]:
  "ext_ax (Senv W Kc Kd Kl c d s n r l z) dd = (case dd of (cn, ps, ty) \<Rightarrow>
     Senv W Kc Kd Kl (Mapping.update (name_lit cn) (ps, ty) c) d s n r l z)"
  by (auto simp: ext_ax_def Senv_def upd_lookup split: prod.splits)

lemma ext_natop_Senv [code]:
  "ext_natop (Senv W Kc Kd Kl c d s n r l z) cn opn = Senv W Kc Kd Kl c d s (Mapping.update (name_lit cn) opn n) r l z"
  by (simp add: ext_natop_def Senv_def upd_lookup)

lemma ext_rule_Senv [code]:
  "ext_rule (Senv W Kc Kd Kl c d s n r l z) R k cn np E =
     (let C = Senv W Kc Kd Kl c d s n r l z;
          rs = (case s_rule C R of Some (k', rs) \<Rightarrow> if k' = k then rs else [] | None \<Rightarrow> []);
          old = (case s_rule C cn of Some x \<Rightarrow> x | None \<Rightarrow> (0, []))
      in Senv W Kc Kd Kl c d s n
        (Mapping.update (name_lit R) (k, (cn, np, E) # rs) (Mapping.update (name_lit cn) old r)) l z)"
  by (simp add: ext_rule_def Senv_def upd_lookup Let_def)

lemma ext_lit_Senv [code]:
  "ext_lit (Senv W Kc Kd Kl c d s n r l z) D =
     Senv W Kc Kd Kl c d s n r (Mapping.update (name_lit D) (lit_entry (Senv W Kc Kd Kl c d s n r l z) D) l) z"
  by (auto simp: ext_lit_def lit_entry_def Senv_def lookup_update' name_eq_iff fun_eq_iff)

section \<open>The base environment\<close>

abbreviation "wenv_empty \<equiv>
  WEnv RBT_Impl.Empty RBT_Impl.Empty RBT_Impl.Empty RBT_Impl.Empty RBT_Impl.Empty"

definition base_wires :: "wentry list" where
  "base_wires =
     [WThm STR ''Nat'' [] (WSort (WSucc WZero)),
      WThm STR ''Nat.zero'' [] (WConst STR ''Nat'' []),
      WThm STR ''Nat.succ'' [] (WForallE (WConst STR ''Nat'' []) (WConst STR ''Nat'' [])),
      WThm STR ''Nat.rec'' [STR ''u''] (WForallE (WForallE (WConst STR ''Nat'' []) (WSort (WParam STR ''u''))) (WForallE (WApp (WBVar 0) (WConst STR ''Nat.zero'' [])) (WForallE (WForallE (WConst STR ''Nat'' []) (WForallE (WApp (WBVar 2) (WBVar 0)) (WApp (WBVar 3) (WApp (WConst STR ''Nat.succ'' []) (WBVar 1))))) (WForallE (WConst STR ''Nat'' []) (WApp (WBVar 3) (WBVar 0)))))),
      WThm STR ''Eq'' [STR ''u_1''] (WForallE (WSort (WParam STR ''u_1'')) (WForallE (WBVar 0) (WForallE (WBVar 1) (WSort WZero)))),
      WThm STR ''Eq.refl'' [STR ''u_1''] (WForallE (WSort (WParam STR ''u_1'')) (WForallE (WBVar 0) (WApp (WApp (WApp (WConst STR ''Eq'' [WParam STR ''u_1'']) (WBVar 1)) (WBVar 0)) (WBVar 0)))),
      WThm STR ''Eq.rec'' [STR ''u'', STR ''u_1''] (WForallE (WSort (WParam STR ''u_1'')) (WForallE (WBVar 0) (WForallE (WForallE (WBVar 1) (WForallE (WApp (WApp (WApp (WConst STR ''Eq'' [WParam STR ''u_1'']) (WBVar 2)) (WBVar 1)) (WBVar 0)) (WSort (WParam STR ''u'')))) (WForallE (WApp (WApp (WBVar 0) (WBVar 1)) (WApp (WApp (WConst STR ''Eq.refl'' [WParam STR ''u_1'']) (WBVar 2)) (WBVar 1))) (WForallE (WBVar 3) (WForallE (WApp (WApp (WApp (WConst STR ''Eq'' [WParam STR ''u_1'']) (WBVar 4)) (WBVar 3)) (WBVar 0)) (WApp (WApp (WBVar 3) (WBVar 1)) (WBVar 0))))))))]"

definition base_wenv :: wenv where
  "base_wenv = foldl wenv_ext wenv_empty base_wires"

lemma base_wenv: "wenv_ok base_wenv \<and> base_senv = senv_of_wenv base_wenv"
proof -
  have ok0: "wenv_ok wenv_empty" by (simp add: wenv_ok_def)
  have "base_senv = foldl ext_entry (senv_of_wenv wenv_empty) (map entry_of_w base_wires)"
    by (simp add: base_senv_def base_wires_def senv_of_wenv_def ext_ax_def tm_of_w_def fun_eq_iff
        nat_ty_def zero_ty_def succ_ty_def natrec_ty_def eq_ty_def eqrefl_ty_def eqrec_ty_def)
  with wenv_exts[OF ok0 refl] show ?thesis by (simp add: base_wenv_def)
qed

lemmas base_senv_code [code] = base_wenv[THEN conjunct2, THEN senv_code]

text \<open>The types of the base, for compiled environments.\<close>
code_reflect Lean_Wenv
  datatypes wenv = _ and RBT_Impl.rbt = _ and RBT_Impl.color = _ and natop = _ and wnatfn = _

end

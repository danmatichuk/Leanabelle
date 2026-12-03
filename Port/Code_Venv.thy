theory Code_Venv
  imports Code_Senv_Wire
begin

text \<open>
  Environments with versions: every entry of a module gets a number, its place in the module's
  order, and the tables keep, for each name, all the values it had, newest first, with the number
  of the entry that gave it. The environment up to an entry (\<open>senv_upto\<close>) is then a view of the
  whole one: a lookup takes the newest value from an earlier entry. So a module's environment can
  be built once, with all its entries, and every entry checked in the view up to it.
\<close>

section \<open>Tables with versions\<close>

type_synonym 'v vtab = "(integer \<times> 'v) list wtab"

datatype venv = VEnv
  (v_const: "(String.literal list \<times> wexpr) vtab")
  (v_defn: "(String.literal list \<times> wexpr \<times> integer \<times> bool) vtab")
  (v_struct: "(String.literal \<times> integer \<times> integer) vtab")
  (v_natop: "wnatfn vtab")
  (v_rule: "(integer \<times> (String.literal \<times> integer \<times> String.literal) list) vtab")

definition venv_ok :: "venv \<Rightarrow> bool" where
  "venv_ok V \<longleftrightarrow> is_rbt (v_const V) \<and> is_rbt (v_defn V) \<and> is_rbt (v_struct V) \<and>
     is_rbt (v_natop V) \<and> is_rbt (v_rule V)"

text \<open>The newest value from an entry before \<open>n\<close>.\<close>
fun vfind :: "(integer \<times> 'v) list \<Rightarrow> integer \<Rightarrow> 'v option" where
  "vfind [] n = None"
| "vfind ((i, x) # r) n = (if i < n then Some x else vfind r n)"

definition vget :: "'v vtab \<Rightarrow> String.literal \<Rightarrow> integer \<Rightarrow> 'v option" where
  "vget t k n = Option.bind (rbt_lookup t k) (\<lambda>l. vfind l n)"

text \<open>The newest value of all.\<close>
definition vhead :: "'v vtab \<Rightarrow> String.literal \<Rightarrow> 'v option" where
  "vhead t k = (case rbt_lookup t k of Some ((i, x) # r) \<Rightarrow> Some x | _ \<Rightarrow> None)"

text \<open>A new value, from entry \<open>i\<close>.\<close>
definition vins :: "'v vtab \<Rightarrow> String.literal \<Rightarrow> integer \<Rightarrow> 'v \<Rightarrow> 'v vtab" where
  "vins t k i x = rbt_insert k ((i, x) # (case rbt_lookup t k of Some l \<Rightarrow> l | None \<Rightarrow> [])) t"

text \<open>All the entries of a table are from entries before \<open>m\<close>.\<close>
definition tab_below :: "'v vtab \<Rightarrow> integer \<Rightarrow> bool" where
  "tab_below t m \<longleftrightarrow> (\<forall>k l j x. rbt_lookup t k = Some l \<longrightarrow> (j, x) \<in> list.set l \<longrightarrow> j < m)"

definition ids_below :: "venv \<Rightarrow> integer \<Rightarrow> bool" where
  "ids_below V m \<longleftrightarrow> tab_below (v_const V) m \<and> tab_below (v_defn V) m \<and> tab_below (v_struct V) m \<and>
     tab_below (v_natop V) m \<and> tab_below (v_rule V) m"

section \<open>The environment up to an entry\<close>

definition senv_upto :: "venv \<Rightarrow> integer \<Rightarrow> senv" where
  "senv_upto V n = \<lparr>
     s_const = (\<lambda>x. map_option (\<lambda>(ps, ty). (map Name ps, tm_of_w ty)) (vget (v_const V) (name_lit x) n)),
     s_defn = (\<lambda>x. map_option defn_of_w (vget (v_defn V) (name_lit x) n)),
     s_struct = (\<lambda>x. map_option (\<lambda>(ctor, np, nf). (Name ctor, nat_of_integer np, nat_of_integer nf))
       (vget (v_struct V) (name_lit x) n)),
     s_natop = (\<lambda>x. map_option natfn_of_w (vget (v_natop V) (name_lit x) n)),
     s_rule = (\<lambda>x. map_option wrule_of (vget (v_rule V) (name_lit x) n)),
     s_litdef = (\<lambda>x. Option.bind (vget (v_defn V) (name_lit x) n) litdef_of_w)\<rparr>"

section \<open>Adding an entry\<close>

text \<open>As \<open>wenv_ext\<close>, with the number \<open>i\<close> of the entry; what is read is the newest value.\<close>
fun vext :: "venv \<Rightarrow> integer \<Rightarrow> wentry \<Rightarrow> venv" where
  "vext (VEnv c d s n r) i (WDef cn ps ty v h) =
     VEnv (vins c cn i (ps, ty))
       (case h of
          Some k \<Rightarrow> vins d cn i (ps, v, k, False)
        | None \<Rightarrow> (case vhead d cn of
            Some (ps', v', k', b) \<Rightarrow> vins d cn i (ps', v', k', False)
          | None \<Rightarrow> d)) s n r"
| "vext (VEnv c d s n r) i (WStruct S ctor ps tyS cty np nf) =
     VEnv (vins (vins c S i (ps, tyS)) ctor i (ps, cty)) d (vins s S i (ctor, np, nf)) n r"
| "vext (VEnv c d s n r) i (WThm cn ps ty) = VEnv (vins c cn i (ps, ty)) d s n r"
| "vext (VEnv c d s n r) i (WRule R k cn np E) =
     (let rs = (case vhead r R of
            Some (k', rs) \<Rightarrow> if nat_of_integer k' = nat_of_integer k then rs else [] | None \<Rightarrow> []);
          old = (case vhead r cn of Some x \<Rightarrow> x | None \<Rightarrow> (0, []))
      in VEnv c d s n (vins (vins r cn i old) R i (k, (cn, np, E) # rs)))"
| "vext (VEnv c d s n r) i (WLitDef D) =
     (case vhead d D of
        Some (ps, v, k, b) \<Rightarrow> VEnv c (vins d D i (ps, v, k, True)) s n r
      | None \<Rightarrow> VEnv c d s n r)"

text \<open>An operation on numbers, as \<open>wenv_natop\<close>.\<close>
fun vnatop :: "venv \<Rightarrow> integer \<Rightarrow> String.literal \<Rightarrow> wnatfn \<Rightarrow> venv" where
  "vnatop (VEnv c d s n r) i cn opn = VEnv c d s (vins n cn i opn) r"

section \<open>Facts about the tables\<close>

lemma vfind_below: "(\<forall>(j, x) \<in> list.set l. j < n) \<Longrightarrow> vfind l n = (case l of [] \<Rightarrow> None | (j, x) # r \<Rightarrow> Some x)"
  by (cases l) auto

lemma vins_ok: "is_rbt t \<Longrightarrow> is_rbt (vins t k i x)"
  by (simp add: vins_def)

lemma vget_vins:
  assumes "is_rbt t"
  shows "vget (vins t k i x) k' n =
    (if k' = k then (if i < n then Some x else vget t k n) else vget t k' n)"
  using assms by (auto simp: vget_def vins_def rbt_lookup_rbt_insert split: option.splits)

text \<open>If all entries of a table are before \<open>n\<close>, the value up to \<open>n\<close> is the newest.\<close>
lemma vget_head: "tab_below t n \<Longrightarrow> vget t k n = vhead t k"
proof -
  assume b: "tab_below t n"
  show ?thesis
  proof (cases "rbt_lookup t k")
    case (Some l)
    with b have "\<forall>(j, x) \<in> list.set l. j < n" by (auto simp: tab_below_def)
    with Some show ?thesis by (auto simp: vget_def vhead_def vfind_below split: list.splits)
  qed (simp add: vget_def vhead_def)
qed

lemma tab_below_mono: "tab_below t m \<Longrightarrow> m \<le> m' \<Longrightarrow> tab_below t m'"
  by (fastforce simp: tab_below_def)

lemma tab_below_vins: "is_rbt t \<Longrightarrow> tab_below t m \<Longrightarrow> i < m \<Longrightarrow> tab_below (vins t k i x) m"
  unfolding tab_below_def vins_def
  by (auto simp: rbt_lookup_rbt_insert split: option.splits if_splits) (metis option.inject)+

lemma vext_ok: "venv_ok V \<Longrightarrow> venv_ok (vext V i w)"
  by (cases V; cases w) (auto simp: venv_ok_def vins_ok Let_def split: option.splits prod.splits)

lemma vnatop_ok: "venv_ok V \<Longrightarrow> venv_ok (vnatop V i cn opn)"
  by (cases V) (simp add: venv_ok_def vins_ok)

lemma ids_below_mono: "ids_below V m \<Longrightarrow> m \<le> m' \<Longrightarrow> ids_below V m'"
  by (auto simp: ids_below_def intro: tab_below_mono)

lemma senv_upto_succ:
  assumes "ids_below V i"
  shows "senv_upto V (i + 1) = senv_upto V i"
proof -
  have e: "vget t k (i + 1) = vget t k i" if "tab_below t i" for t :: "'v vtab" and k
    using that vget_head[OF that] vget_head[OF tab_below_mono[OF that, of "i + 1"]] by simp
  from assms have "tab_below (v_const V) i" "tab_below (v_defn V) i" "tab_below (v_struct V) i"
    "tab_below (v_natop V) i" "tab_below (v_rule V) i" by (simp_all add: ids_below_def)
  then show ?thesis by (simp add: senv_upto_def e)
qed

lemma vext_below:
  "venv_ok V \<Longrightarrow> ids_below V m \<Longrightarrow> i < m \<Longrightarrow> ids_below (vext V i w) m"
  by (cases V; cases w)
    (auto simp: venv_ok_def ids_below_def tab_below_vins vins_ok Let_def split: option.splits prod.splits)

lemma vnatop_below:
  "venv_ok V \<Longrightarrow> ids_below V m \<Longrightarrow> i < m \<Longrightarrow> ids_below (vnatop V i cn opn) m"
  by (cases V) (simp add: venv_ok_def ids_below_def tab_below_vins)

section \<open>The view up to an entry is the environment after the entries before it\<close>

text \<open>An entry is not seen before it.\<close>
lemma senv_upto_vext_before:
  assumes "venv_ok V" "n \<le> i"
  shows "senv_upto (vext V i w) n = senv_upto V n"
  using assms
  by (cases V; cases w)
    (auto simp: senv_upto_def venv_ok_def vget_vins vins_ok Let_def fun_eq_iff
      split: option.splits prod.splits)

text \<open>After an entry, with every earlier entry from before it, the view is the environment extended by it.\<close>
lemma senv_upto_vext:
  assumes ok: "venv_ok V" and b: "ids_below V i" and n: "i < n"
  shows "senv_upto (vext V i w) n = ext_entry (senv_upto V n) (entry_of_w w)"
proof -
  from b n have b': "ids_below V n" by (auto simp: ids_below_def intro: tab_below_mono)
  then have h: "vget (v_const V) k n = vhead (v_const V) k" "vget (v_defn V) k n = vhead (v_defn V) k"
    "vget (v_struct V) k n = vhead (v_struct V) k" "vget (v_natop V) k n = vhead (v_natop V) k"
    "vget (v_rule V) k n = vhead (v_rule V) k" for k
    by (simp_all add: ids_below_def vget_head)
  show ?thesis
  proof (cases V)
    case (VEnv c d s nn r)
    with ok have rb: "is_rbt c" "is_rbt d" "is_rbt s" "is_rbt nn" "is_rbt r" by (simp_all add: venv_ok_def)
    from h VEnv have hd: "\<And>k. vget d k n = vhead d k" and hr: "\<And>k. vget r k n = vhead r k"
      and hc: "\<And>k. vget c k n = vhead c k" by simp_all
    show ?thesis
    proof (cases w)
      case (WDef cn ps ty v hh)
      with VEnv rb n hd show ?thesis
        by (auto simp: senv_upto_def ext1_def vget_vins vins_ok fun_eq_iff name_eq_lit
            defn_of_w_def litdef_of_w_def split: option.splits prod.splits)
    next
      case (WStruct S ctor ps tyS cty np nf)
      with VEnv rb n show ?thesis
        by (auto simp: senv_upto_def ext_struct_def vget_vins vins_ok fun_eq_iff name_eq_lit)
    next
      case (WThm cn ps ty)
      with VEnv rb n show ?thesis
        by (auto simp: senv_upto_def ext_ax_def vget_vins vins_ok fun_eq_iff name_eq_lit)
    next
      case (WRule R k cn np E)
      with VEnv rb n hr show ?thesis
        by (auto simp: senv_upto_def ext_rule_def vget_vins vins_ok fun_eq_iff name_eq_lit
            Let_def wrule_of_def split: option.splits)
    next
      case (WLitDef D)
      with VEnv rb n hd show ?thesis
        by (auto simp: senv_upto_def ext_lit_def lit_entry_def vget_vins vins_ok fun_eq_iff
            name_eq_lit defn_of_w_def litdef_of_w_def split: option.splits)
    qed
  qed
qed

lemma senv_upto_vnatop:
  assumes ok: "venv_ok V" and n: "i < n"
  shows "senv_upto (vnatop V i cn opn) n = ext_natop (senv_upto V n) (Name cn) (natfn_of_w opn)"
  using assms
  by (cases V) (auto simp: senv_upto_def ext_natop_def venv_ok_def vget_vins fun_eq_iff name_eq_lit)

section \<open>A module's entries, numbered\<close>

text \<open>The entries \<open>ws\<close>, numbered from \<open>i\<close> on.\<close>
fun vexts :: "venv \<Rightarrow> integer \<Rightarrow> wentry list \<Rightarrow> venv" where
  "vexts V i [] = V"
| "vexts V i (w # ws) = vexts (vext V i w) (i + 1) ws"

lemma vexts_ok: "venv_ok V \<Longrightarrow> venv_ok (vexts V i ws)"
  by (induction ws arbitrary: V i) (simp_all add: vext_ok)

text \<open>Later entries are not seen.\<close>
lemma senv_upto_vexts_before:
  "venv_ok V \<Longrightarrow> n \<le> i \<Longrightarrow> senv_upto (vexts V i ws) n = senv_upto V n"
proof (induction ws arbitrary: V i)
  case (Cons w ws)
  from Cons.IH[OF vext_ok[OF Cons.prems(1)], of "i + 1"] Cons.prems
    senv_upto_vext_before[OF Cons.prems(1), of n i w]
  show ?case by simp
qed simp

text \<open>
  With everything in \<open>V\<close> before \<open>i\<close>: the view of the whole up to the \<open>m\<close>-th of the new entries is
  the environment up to \<open>i\<close> extended by the entries before it.
\<close>
theorem senv_upto_vexts:
  "venv_ok V \<Longrightarrow> ids_below V i \<Longrightarrow> m \<le> length ws \<Longrightarrow>
   senv_upto (vexts V i ws) (i + integer_of_nat m) =
   foldl ext_entry (senv_upto V i) (map entry_of_w (take m ws))"
proof (induction ws arbitrary: V i m)
  case Nil
  then show ?case by (simp add: integer_of_nat_eq_of_nat)
next
  case (Cons w ws)
  have ok': "venv_ok (vext V i w)" by (rule vext_ok[OF Cons.prems(1)])
  show ?case
  proof (cases m)
    case 0
    have "senv_upto (vexts (vext V i w) (i + 1) ws) i = senv_upto (vext V i w) i"
      by (rule senv_upto_vexts_before[OF ok']) simp
    also have "\<dots> = senv_upto V i" by (rule senv_upto_vext_before[OF Cons.prems(1)]) simp
    finally show ?thesis using 0 by (simp add: integer_of_nat_eq_of_nat)
  next
    case (Suc m')
    have b': "ids_below (vext V i w) (i + 1)"
      by (rule vext_below[OF Cons.prems(1) ids_below_mono[OF Cons.prems(2)]]) simp_all
    from Cons.prems(3) Suc have m': "m' \<le> length ws" by simp
    have e: "i + integer_of_nat m = (i + 1) + integer_of_nat m'"
      by (simp add: Suc integer_of_nat_eq_of_nat)
    from Cons.IH[OF ok' b' m'] e[symmetric]
    have "senv_upto (vexts V i (w # ws)) (i + integer_of_nat m) =
        foldl ext_entry (senv_upto (vext V i w) (i + 1)) (map entry_of_w (take m' ws))" by simp
    also have "senv_upto (vext V i w) (i + 1) = ext_entry (senv_upto V (i + 1)) (entry_of_w w)"
      by (rule senv_upto_vext[OF Cons.prems(1,2)]) simp
    also have "senv_upto V (i + 1) = senv_upto V i" by (rule senv_upto_succ[OF Cons.prems(2)])
    finally show ?thesis by (simp add: Suc)
  qed
qed


section \<open>The environment of a chain\<close>

text \<open>The environment \<open>E\<close> is the one of the compiled base \<open>V\<close> up to entry \<open>i\<close>, which is after all of it.\<close>
definition veq :: "venv \<Rightarrow> integer \<Rightarrow> senv \<Rightarrow> bool" where
  "veq V i E \<longleftrightarrow> venv_ok V \<and> ids_below V i \<and> E = senv_upto V i"

lemma vexts_below:
  "venv_ok V \<Longrightarrow> ids_below V i \<Longrightarrow> ids_below (vexts V i ws) (i + integer_of_nat (length ws))"
proof (induction ws arbitrary: V i)
  case Nil
  then show ?case by (simp add: integer_of_nat_eq_of_nat)
next
  case (Cons w ws)
  have "ids_below (vext V i w) (i + 1)"
    by (rule vext_below[OF Cons.prems(1) ids_below_mono[OF Cons.prems(2)]]) simp_all
  from Cons.IH[OF vext_ok[OF Cons.prems(1)] this]
  show ?case by (simp add: integer_of_nat_eq_of_nat add.assoc)
qed

lemma veq_exts:
  "veq V i E \<Longrightarrow>
   veq (vexts V i ws) (i + integer_of_nat (length ws)) (foldl ext_entry E (map entry_of_w ws))"
  unfolding veq_def
  using senv_upto_vexts[of V i "length ws" ws] vexts_ok vexts_below by auto

lemma veq_ext:
  "veq V i E \<Longrightarrow> veq (vext V i w) (i + 1) (ext_entry E (entry_of_w w))"
  using veq_exts[of V i E "[w]"] by (simp add: integer_of_nat_eq_of_nat)

lemma veq_ax:
  "veq V i E \<Longrightarrow> veq (vext V i (WThm c ps ty)) (i + 1) (ext_ax E (Name c, map Name ps, tm_of_w ty))"
  using veq_ext[of V i E "WThm c ps ty"] by simp

lemma veq_natop:
  assumes "veq V i E"
  shows "veq (vnatop V i cn opn) (i + 1) (ext_natop E (Name cn) (natfn_of_w opn))"
proof -
  from assms have ok: "venv_ok V" and b: "ids_below V i" and e: "E = senv_upto V i"
    by (simp_all add: veq_def)
  have b': "ids_below (vnatop V i cn opn) (i + 1)"
    by (rule vnatop_below[OF ok ids_below_mono[OF b]]) simp_all
  have "senv_upto (vnatop V i cn opn) (i + 1) = ext_natop (senv_upto V (i + 1)) (Name cn) (natfn_of_w opn)"
    by (rule senv_upto_vnatop[OF ok]) simp
  with senv_upto_succ[OF b] e b' vnatop_ok[OF ok] show ?thesis by (simp add: veq_def)
qed

text \<open>The view after the \<open>m\<close>-th entry is the one before it extended by it.\<close>
lemma senv_upto_vexts_step:
  assumes ok: "venv_ok V" and b: "ids_below V i" and m: "m < length ws"
  shows "senv_upto (vexts V i ws) (i + integer_of_nat (Suc m)) =
    ext_entry (senv_upto (vexts V i ws) (i + integer_of_nat m)) (entry_of_w (ws ! m))"
  using senv_upto_vexts[OF ok b, of "Suc m" ws] senv_upto_vexts[OF ok b, of m ws] m
  by (simp add: take_Suc_conv_app_nth)

section \<open>Checking every entry in its own view\<close>

text \<open>
  Entries from the \<open>i\<close>-th on, each checked in the view up to it, with the proofs \<open>ps\<close> of the
  theorems among them, in order. The views are of one environment that holds all of them.
\<close>
fun ok_seq :: "venv \<Rightarrow> integer \<Rightarrow> entry list \<Rightarrow> tm list \<Rightarrow> bool" where
  "ok_seq V i [] ps = True"
| "ok_seq V i (EItem it # es) ps = (ok_item (senv_upto V i) it \<and> ok_seq V (i + 1) es ps)"
| "ok_seq V i (EThm d # es) (p # ps) = (ok_thm (senv_upto V i) d p \<and> ok_seq V (i + 1) es ps)"
| "ok_seq V i (EThm d # es) [] = False"
| "ok_seq V i (ERule R n c np E # es) ps = ok_seq V (i + 1) es ps"

fun ok_seq_stmts :: "venv \<Rightarrow> integer \<Rightarrow> entry list \<Rightarrow> bool" where
  "ok_seq_stmts V i [] = True"
| "ok_seq_stmts V i (EItem it # es) = (ok_item (senv_upto V i) it \<and> ok_seq_stmts V (i + 1) es)"
| "ok_seq_stmts V i (EThm d # es) =
     (ok_ax (senv_upto V i) d \<and> s_prop_ok (senv_upto V i) (snd (snd d)) \<and> ok_seq_stmts V (i + 1) es)"
| "ok_seq_stmts V i (ERule R n c np E # es) = ok_seq_stmts V (i + 1) es"

text \<open>One entry, checked in a view, is checked as a list of one.\<close>
lemma ok_seq_head:
  "ok_seq V i (e # es) ps \<Longrightarrow> \<exists>ps1 ps2. ps = ps1 @ ps2 \<and> ok_entries (senv_upto V i) [e] ps1 \<and> ok_seq V (i + 1) es ps2"
  by (cases e; cases ps) (auto intro: exI[of _ "[]"] exI[of _ "[_]"])

theorem inv_seq:
  assumes ok: "venv_ok V0" and b: "ids_below V0 i0" and am: "a + m \<le> length ws"
    and inv: "inv M (senv_upto (vexts V0 i0 ws) (i0 + integer_of_nat a))"
    and seq: "ok_seq (vexts V0 i0 ws) (i0 + integer_of_nat a) (map entry_of_w (take m (drop a ws))) ps"
  shows "inv (foldl add_entry M (map entry_of_w (take m (drop a ws))))
    (senv_upto (vexts V0 i0 ws) (i0 + integer_of_nat (a + m)))"
  using am inv seq
proof (induction m arbitrary: a M ps)
  case 0
  then show ?case by simp
next
  case (Suc m)
  let ?V = "vexts V0 i0 ws"
  from Suc.prems(1) have a: "a < length ws" by simp
  have tk: "take (Suc m) (drop a ws) = ws ! a # take m (drop (Suc a) ws)"
    using a by (simp add: Cons_nth_drop_Suc[symmetric])
  from Suc.prems(3) tk obtain ps1 ps2 where
    h: "ok_entries (senv_upto ?V (i0 + integer_of_nat a)) [entry_of_w (ws ! a)] ps1"
    and r: "ok_seq ?V (i0 + integer_of_nat a + 1) (map entry_of_w (take m (drop (Suc a) ws))) ps2"
    by (auto dest!: ok_seq_head)
  from inv_entries[OF Suc.prems(2) h]
  have i1: "inv (add_entry M (entry_of_w (ws ! a))) (ext_entry (senv_upto ?V (i0 + integer_of_nat a)) (entry_of_w (ws ! a)))"
    by simp
  have "ext_entry (senv_upto ?V (i0 + integer_of_nat a)) (entry_of_w (ws ! a)) = senv_upto ?V (i0 + integer_of_nat (Suc a))"
    by (rule senv_upto_vexts_step[OF ok b a, symmetric])
  with i1 have i2: "inv (add_entry M (entry_of_w (ws ! a))) (senv_upto ?V (i0 + integer_of_nat (Suc a)))" by simp
  have e: "i0 + integer_of_nat a + 1 = i0 + integer_of_nat (Suc a)" by (simp add: integer_of_nat_eq_of_nat)
  from Suc.IH[of "Suc a", OF _ i2] Suc.prems(1) r e
  have "inv (foldl add_entry (add_entry M (entry_of_w (ws ! a))) (map entry_of_w (take m (drop (Suc a) ws))))
      (senv_upto ?V (i0 + integer_of_nat (Suc a + m)))" by simp
  with tk show ?case by simp
qed

theorem inv_seq_ex:
  assumes "venv_ok V0" "ids_below V0 i0" "a + m \<le> length ws"
    "inv M (senv_upto (vexts V0 i0 ws) (i0 + integer_of_nat a))"
    "\<exists>ps. ok_seq (vexts V0 i0 ws) (i0 + integer_of_nat a) (map entry_of_w (take m (drop a ws))) ps"
  shows "inv (foldl add_entry M (map entry_of_w (take m (drop a ws))))
    (senv_upto (vexts V0 i0 ws) (i0 + integer_of_nat (a + m)))"
  using assms inv_seq by blast

text \<open>Without proofs: what is checked of each entry is what \<open>ok_stmts\<close> checks.\<close>
lemma ok_seq_stmts_head:
  "ok_seq_stmts V i (e # es) \<Longrightarrow> ok_stmts (senv_upto V i) [e] \<and> ok_seq_stmts V (i + 1) es"
  by (cases e) simp_all



fun accepted_seq :: "venv \<Rightarrow> integer \<Rightarrow> entry list \<Rightarrow> tm list \<Rightarrow> bool list" where
  "accepted_seq V i [] ps = []"
| "accepted_seq V i (EItem it # es) ps = ok_item (senv_upto V i) it # accepted_seq V (i + 1) es ps"
| "accepted_seq V i (EThm d # es) (p # ps) = ok_thm (senv_upto V i) d p # accepted_seq V (i + 1) es ps"
| "accepted_seq V i (EThm d # es) [] = False # accepted_seq V (i + 1) es []"
| "accepted_seq V i (ERule R n c np E # es) ps =
     (s_const (senv_upto V i) E \<noteq> None) # accepted_seq V (i + 1) es ps"

fun accepted_seq_stmts :: "venv \<Rightarrow> integer \<Rightarrow> entry list \<Rightarrow> bool list" where
  "accepted_seq_stmts V i [] = []"
| "accepted_seq_stmts V i (EItem it # es) = ok_item (senv_upto V i) it # accepted_seq_stmts V (i + 1) es"
| "accepted_seq_stmts V i (EThm d # es) =
     (ok_ax (senv_upto V i) d \<and> s_prop_ok (senv_upto V i) (snd (snd d))) # accepted_seq_stmts V (i + 1) es"
| "accepted_seq_stmts V i (ERule R n c np E # es) =
     (s_const (senv_upto V i) E \<noteq> None) # accepted_seq_stmts V (i + 1) es"

section \<open>Views in generated code\<close>

text \<open>The newest version before \<open>n\<close>, with its number.\<close>
fun vfindi :: "(integer \<times> 'v) list \<Rightarrow> integer \<Rightarrow> (integer \<times> 'v) option" where
  "vfindi [] n = None"
| "vfindi ((i, x) # r) n = (if i < n then Some (i, x) else vfindi r n)"

lemma vfind_vfindi: "vfind l n = map_option snd (vfindi l n)"
  by (induction l n rule: vfind.induct) simp_all

definition vgeti :: "'v vtab \<Rightarrow> String.literal \<Rightarrow> integer \<Rightarrow> (integer \<times> 'v) option" where
  "vgeti t k n = Option.bind (rbt_lookup t k) (\<lambda>l. vfindi l n)"

lemma vget_vgeti: "vget t k n = map_option snd (vgeti t k n)"
  by (simp add: vget_def vgeti_def vfind_vfindi split: Option.bind_splits option.splits)

text \<open>
  A view of a compiled environment, in generated code: the conversions of the wire forms of the
  constants and definitions are cached in tables, by name and the number of the version, so that
  the views of one evaluation share them (\<open>ok_seq_m\<close>).
\<close>
definition VSenv ::
  "venv \<Rightarrow> integer \<Rightarrow> (String.literal \<times> integer, name list \<times> tm) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, name list \<times> tm \<times> nat) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, litdef option) smemo_tab \<Rightarrow> 'z \<Rightarrow> 'z senv_scheme" where
  "VSenv V n Kc Kd Kl z = \<lparr>
     s_const = s_const (senv_upto V n), s_defn = s_defn (senv_upto V n),
     s_struct = s_struct (senv_upto V n), s_natop = s_natop (senv_upto V n),
     s_rule = s_rule (senv_upto V n), s_litdef = s_litdef (senv_upto V n), \<dots> = z\<rparr>"

text \<open>
  A view with what was added to it since, in tables over it, as \<open>Senv\<close> has them over its base:
  the checks extend the environment they check in (\<open>ext_ax\<close> in \<open>acc_ok\<close>, for example).
\<close>
definition VSenvX ::
  "venv \<Rightarrow> integer \<Rightarrow> (String.literal \<times> integer, name list \<times> tm) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, name list \<times> tm \<times> nat) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, litdef option) smemo_tab \<Rightarrow>
   (String.literal, name list \<times> tm) mapping \<Rightarrow>
   (String.literal, name list \<times> tm \<times> nat) mapping \<Rightarrow>
   (String.literal, name \<times> nat \<times> nat) mapping \<Rightarrow> (String.literal, natfn) mapping \<Rightarrow>
   (String.literal, nat \<times> (name \<times> nat \<times> name) list) mapping \<Rightarrow>
   (String.literal, litdef option) mapping \<Rightarrow> 'z \<Rightarrow> 'z senv_scheme" where
  "VSenvX V m Kc Kd Kl c d s n r l z = \<lparr>
     s_const = (\<lambda>x. case Mapping.lookup c (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_const (senv_upto V m) x),
     s_defn = (\<lambda>x. case Mapping.lookup d (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_defn (senv_upto V m) x),
     s_struct = (\<lambda>x. case Mapping.lookup s (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_struct (senv_upto V m) x),
     s_natop = (\<lambda>x. case Mapping.lookup n (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_natop (senv_upto V m) x),
     s_rule = (\<lambda>x. case Mapping.lookup r (name_lit x) of
        Some v \<Rightarrow> Some v | None \<Rightarrow> s_rule (senv_upto V m) x),
     s_litdef = (\<lambda>x. case Mapping.lookup l (name_lit x) of
        Some v \<Rightarrow> v | None \<Rightarrow> s_litdef (senv_upto V m) x), \<dots> = z\<rparr>"

code_datatype Senv VSenvX

lemma VSenv_code [code]:
  "VSenv V m Kc Kd Kl z =
   VSenvX V m Kc Kd Kl Mapping.empty Mapping.empty Mapping.empty Mapping.empty Mapping.empty Mapping.empty z"
  by (simp add: VSenv_def VSenvX_def)

lemma VSenvX_sel [code]:
  "s_const (VSenvX V m Kc Kd Kl c d s n r l z) x = (case Mapping.lookup c (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> (case vgeti (v_const V) (name_lit x) m of
       Some (j, v) \<Rightarrow> Some (smemo Kc (hash_wlit (name_lit x) + j)
         (\<lambda>_. case v of (ps, ty) \<Rightarrow> (map Name ps, tm_of_w ty)) (name_lit x, j))
     | None \<Rightarrow> None))"
  "s_defn (VSenvX V m Kc Kd Kl c d s n r l z) x = (case Mapping.lookup d (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> (case vgeti (v_defn V) (name_lit x) m of
       Some (j, v) \<Rightarrow> Some (smemo Kd (hash_wlit (name_lit x) + j) (\<lambda>_. defn_of_w v) (name_lit x, j))
     | None \<Rightarrow> None))"
  "s_litdef (VSenvX V m Kc Kd Kl c d s n r l z) x = (case Mapping.lookup l (name_lit x) of
     Some v \<Rightarrow> v
   | None \<Rightarrow> (case vgeti (v_defn V) (name_lit x) m of
       Some (j, v) \<Rightarrow> smemo Kl (hash_wlit (name_lit x) + j) (\<lambda>_. litdef_of_w v) (name_lit x, j)
     | None \<Rightarrow> None))"
  "s_struct (VSenvX V m Kc Kd Kl c d s n r l z) x = (case Mapping.lookup s (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> map_option (\<lambda>(j, (ctor, np, nf)). (Name ctor, nat_of_integer np, nat_of_integer nf))
       (vgeti (v_struct V) (name_lit x) m))"
  "s_natop (VSenvX V m Kc Kd Kl c d s n r l z) x = (case Mapping.lookup n (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> map_option (\<lambda>(j, f). natfn_of_w f) (vgeti (v_natop V) (name_lit x) m))"
  "s_rule (VSenvX V m Kc Kd Kl c d s n r l z) x = (case Mapping.lookup r (name_lit x) of
     Some v \<Rightarrow> Some v
   | None \<Rightarrow> map_option (\<lambda>(j, r). wrule_of r) (vgeti (v_rule V) (name_lit x) m))"
  by (auto simp: VSenvX_def senv_upto_def smemo_def vget_vgeti option.map_comp comp_def split_def
      split: option.splits)

lemma ext1_VSenvX [code]:
  "ext1 (VSenvX V m Kc Kd Kl c d s n r l z) dd = (case dd of (cn, ps, ty, v, h) \<Rightarrow>
     VSenvX V m Kc Kd Kl (Mapping.update (name_lit cn) (ps, ty) c)
       (case h of Some k \<Rightarrow> Mapping.update (name_lit cn) (ps, v, k) d | None \<Rightarrow> d) s n r
       (Mapping.update (name_lit cn) None l) z)"
  by (auto simp: ext1_def VSenvX_def upd_lookup lookup_update' name_eq_iff fun_eq_iff split: prod.splits option.splits)

lemma ext_struct_VSenvX [code]:
  "ext_struct (VSenvX V m Kc Kd Kl c d s n r l z) dd = (case dd of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     VSenvX V m Kc Kd Kl (Mapping.update (name_lit ctor) (ps, cty) (Mapping.update (name_lit S) (ps, tyS) c)) d
       (Mapping.update (name_lit S) (ctor, np, nf) s) n r l z)"
  by (auto simp: ext_struct_def VSenvX_def upd_lookup split: prod.splits)

lemma ext_ax_VSenvX [code]:
  "ext_ax (VSenvX V m Kc Kd Kl c d s n r l z) dd = (case dd of (cn, ps, ty) \<Rightarrow>
     VSenvX V m Kc Kd Kl (Mapping.update (name_lit cn) (ps, ty) c) d s n r l z)"
  by (auto simp: ext_ax_def VSenvX_def upd_lookup split: prod.splits)

lemma ext_natop_VSenvX [code]:
  "ext_natop (VSenvX V m Kc Kd Kl c d s n r l z) cn opn =
   VSenvX V m Kc Kd Kl c d s (Mapping.update (name_lit cn) opn n) r l z"
  by (simp add: ext_natop_def VSenvX_def upd_lookup)

lemma ext_rule_VSenvX [code]:
  "ext_rule (VSenvX V m Kc Kd Kl c d s n r l z) R k cn np E =
     (let C = VSenvX V m Kc Kd Kl c d s n r l z;
          rs = (case s_rule C R of Some (k', rs) \<Rightarrow> if k' = k then rs else [] | None \<Rightarrow> []);
          old = (case s_rule C cn of Some x \<Rightarrow> x | None \<Rightarrow> (0, []))
      in VSenvX V m Kc Kd Kl c d s n
        (Mapping.update (name_lit R) (k, (cn, np, E) # rs) (Mapping.update (name_lit cn) old r)) l z)"
  by (simp add: ext_rule_def VSenvX_def upd_lookup Let_def)

lemma ext_lit_VSenvX [code]:
  "ext_lit (VSenvX V m Kc Kd Kl c d s n r l z) D =
     VSenvX V m Kc Kd Kl c d s n r (Mapping.update (name_lit D) (lit_entry (VSenvX V m Kc Kd Kl c d s n r l z) D) l) z"
  by (auto simp: ext_lit_def lit_entry_def VSenvX_def lookup_update' name_eq_iff fun_eq_iff)

lemma VSenv_sel:
  "s_const (VSenv V n Kc Kd Kl z) x = (case vgeti (v_const V) (name_lit x) n of
     Some (j, v) \<Rightarrow> Some (smemo Kc (hash_wlit (name_lit x) + j)
       (\<lambda>_. case v of (ps, ty) \<Rightarrow> (map Name ps, tm_of_w ty)) (name_lit x, j))
   | None \<Rightarrow> None)"
  "s_defn (VSenv V n Kc Kd Kl z) x = (case vgeti (v_defn V) (name_lit x) n of
     Some (j, v) \<Rightarrow> Some (smemo Kd (hash_wlit (name_lit x) + j) (\<lambda>_. defn_of_w v) (name_lit x, j))
   | None \<Rightarrow> None)"
  "s_litdef (VSenv V n Kc Kd Kl z) x = (case vgeti (v_defn V) (name_lit x) n of
     Some (j, v) \<Rightarrow> smemo Kl (hash_wlit (name_lit x) + j) (\<lambda>_. litdef_of_w v) (name_lit x, j)
   | None \<Rightarrow> None)"
  "s_struct (VSenv V n Kc Kd Kl z) x =
     map_option (\<lambda>(j, (ctor, np, nf)). (Name ctor, nat_of_integer np, nat_of_integer nf))
       (vgeti (v_struct V) (name_lit x) n)"
  "s_natop (VSenv V n Kc Kd Kl z) x = map_option (\<lambda>(j, f). natfn_of_w f) (vgeti (v_natop V) (name_lit x) n)"
  "s_rule (VSenv V n Kc Kd Kl z) x = map_option (\<lambda>(j, r). wrule_of r) (vgeti (v_rule V) (name_lit x) n)"
  by (auto simp: VSenv_def senv_upto_def smemo_def vget_vgeti option.map_comp comp_def split_def
      split: option.splits)

lemma senv_upto_VSenv: "senv_upto V n = VSenv V n Kc Kd Kl ()"
  by (simp add: VSenv_def)

lemma senv_upto_code [code]: "senv_upto V n = VSenv V n SMemo_Tab SMemo_Tab SMemo_Tab ()"
  by (rule senv_upto_VSenv)

text \<open>The code equation of the environment of a chain.\<close>
lemma veq_code: "veq V i E \<Longrightarrow> E = VSenv V i SMemo_Tab SMemo_Tab SMemo_Tab ()"
  by (simp add: veq_def senv_upto_VSenv)

text \<open>The checks of a run, with tables that its views share.\<close>
definition ok_seq_m :: "(String.literal \<times> integer, name list \<times> tm) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, name list \<times> tm \<times> nat) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, litdef option) smemo_tab \<Rightarrow> venv \<Rightarrow> integer \<Rightarrow> entry list \<Rightarrow> tm list \<Rightarrow> bool" where
  "ok_seq_m Kc Kd Kl V i es ps = ok_seq V i es ps"

lemma ok_seq_m_code [code]:
  "ok_seq_m Kc Kd Kl V i [] ps = True"
  "ok_seq_m Kc Kd Kl V i (EItem it # es) ps =
     (ok_item (VSenv V i Kc Kd Kl ()) it \<and> ok_seq_m Kc Kd Kl V (i + 1) es ps)"
  "ok_seq_m Kc Kd Kl V i (EThm d # es) (p # ps) =
     (ok_thm (VSenv V i Kc Kd Kl ()) d p \<and> ok_seq_m Kc Kd Kl V (i + 1) es ps)"
  "ok_seq_m Kc Kd Kl V i (EThm d # es) [] = False"
  "ok_seq_m Kc Kd Kl V i (ERule R n c np E # es) ps = ok_seq_m Kc Kd Kl V (i + 1) es ps"
  by (simp_all add: ok_seq_m_def senv_upto_VSenv[symmetric])

lemma ok_seq_code [code]: "ok_seq V i es ps = ok_seq_m SMemo_Tab SMemo_Tab SMemo_Tab V i es ps"
  by (simp add: ok_seq_m_def)

definition ok_seq_stmts_m :: "(String.literal \<times> integer, name list \<times> tm) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, name list \<times> tm \<times> nat) smemo_tab \<Rightarrow>
   (String.literal \<times> integer, litdef option) smemo_tab \<Rightarrow> venv \<Rightarrow> integer \<Rightarrow> entry list \<Rightarrow> bool" where
  "ok_seq_stmts_m Kc Kd Kl V i es = ok_seq_stmts V i es"

lemma ok_seq_stmts_m_code [code]:
  "ok_seq_stmts_m Kc Kd Kl V i [] = True"
  "ok_seq_stmts_m Kc Kd Kl V i (EItem it # es) =
     (ok_item (VSenv V i Kc Kd Kl ()) it \<and> ok_seq_stmts_m Kc Kd Kl V (i + 1) es)"
  "ok_seq_stmts_m Kc Kd Kl V i (EThm d # es) =
     (ok_ax (VSenv V i Kc Kd Kl ()) d \<and> s_prop_ok (VSenv V i Kc Kd Kl ()) (snd (snd d)) \<and>
      ok_seq_stmts_m Kc Kd Kl V (i + 1) es)"
  "ok_seq_stmts_m Kc Kd Kl V i (ERule R n c np E # es) = ok_seq_stmts_m Kc Kd Kl V (i + 1) es"
  by (simp_all add: ok_seq_stmts_m_def senv_upto_VSenv[symmetric])

lemma ok_seq_stmts_code [code]: "ok_seq_stmts V i es = ok_seq_stmts_m SMemo_Tab SMemo_Tab SMemo_Tab V i es"
  by (simp add: ok_seq_stmts_m_def)

text \<open>The base environment, numbered.\<close>
abbreviation "venv_empty \<equiv>
  VEnv RBT_Impl.Empty RBT_Impl.Empty RBT_Impl.Empty RBT_Impl.Empty RBT_Impl.Empty"

definition base_venv :: venv where
  "base_venv = vexts venv_empty 0 base_wires"

lemma base_venv: "veq base_venv (integer_of_nat (length base_wires)) base_senv"
proof -
  have ok0: "venv_ok venv_empty" by (simp add: venv_ok_def)
  have b0: "ids_below venv_empty 0" by (simp add: ids_below_def tab_below_def)
  have e0: "senv_upto venv_empty 0 = senv_of_wenv wenv_empty"
    by (simp add: senv_upto_def senv_of_wenv_def vget_def)
  from veq_exts[of venv_empty 0 "senv_upto venv_empty 0" base_wires] ok0 b0
  have "veq base_venv (integer_of_nat (length base_wires))
      (foldl ext_entry (senv_upto venv_empty 0) (map entry_of_w base_wires))"
    by (simp add: veq_def base_venv_def)
  moreover have "foldl ext_entry (senv_of_wenv wenv_empty) (map entry_of_w base_wires) = base_senv"
    using base_wenv wenv_exts[of wenv_empty "senv_of_wenv wenv_empty" base_wires]
    by (simp add: base_wenv_def wenv_ok_def)
  ultimately show ?thesis by (simp add: e0)
qed

section \<open>For the loader\<close>

lemma integer_of_nat_numeral [simp]: "integer_of_nat (numeral n) = numeral n"
  by (simp add: integer_of_nat_eq_of_nat)

lemma integer_of_nat_zero [simp]: "integer_of_nat 0 = 0"
  by (simp add: integer_of_nat_eq_of_nat)

lemma integer_of_nat_one [simp]: "integer_of_nat 1 = 1" "integer_of_nat (Suc 0) = 1"
  by (simp_all add: integer_of_nat_eq_of_nat)

text \<open>A run starts where the chain is.\<close>
lemma veq_start:
  "veq V i E \<Longrightarrow> inv M E \<Longrightarrow> inv M (senv_upto (vexts V i ws) (i + integer_of_nat 0))"
  using senv_upto_vexts_before[of V i i ws] by (simp add: veq_def)

text \<open>And the chain goes on after it.\<close>
lemma veq_vexts_all:
  "veq V i E \<Longrightarrow> m = length ws \<Longrightarrow>
   veq (vexts V i ws) (i + integer_of_nat m) (senv_upto (vexts V i ws) (i + integer_of_nat m))"
  by (simp add: veq_def vexts_ok vexts_below)

lemma base_venv_7: "veq base_venv 7 base_senv"
  using base_venv by (simp add: base_wires_def integer_of_nat_eq_of_nat)

lemma ok_seq_ex_I: "ok_seq V i es ps \<Longrightarrow> \<exists>ps. ok_seq V i es ps"
  by blast

text \<open>
  The chain carries only that the environment has a valid model, not the model: a step from
  some model to an extension of it gives that the next environment has one. A model is chosen
  where declarations are ported (\<open>Lean_Port\<close>: \<open>someI_ex\<close>).
\<close>
lemma ex_inv_I: "inv M C \<Longrightarrow> \<exists>M. inv M C"
  by blast

lemma ex_inv_lift: "\<exists>M. inv M C \<Longrightarrow> (\<And>M. inv M C \<Longrightarrow> inv (F M) C') \<Longrightarrow> \<exists>M. inv M C'"
  by blast

code_reflect Lean_Venv
  datatypes venv = _

end

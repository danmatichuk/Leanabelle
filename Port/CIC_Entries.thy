theory CIC_Entries
  imports CIC_Port
begin

text \<open>
  Environments that keep no proofs.

  A theorem is added to an environment by its statement alone, like an axiom: the constant gets
  its type, and in the model it is the proof. That this is sound is what checking the theorem's
  proof shows, once: the proof term is an element of the statement's value, so the statement is
  inhabited. After that the proof term is not needed, and it occurs neither in the environment
  nor in the model.
\<close>

section \<open>The constants and parameters of a term, each subterm once\<close>

text \<open>
  Before a declaration is checked, its terms are looked through for constants that are not
  declared, level parameters that are not its own, and free variables (\<open>ok1\<close>, \<open>ok_ax\<close>). These
  are defined on expressions as trees, with a list entry for every occurrence. A term from Lean
  is a graph with shared subterms: the proof of \<open>CommAlgCat.instMonoidalCategory._proof_18\<close> has
  5113 nodes, which are 10^9 as a tree, and looking through it as a tree filled the heap before
  the checker was asked anything. In code what is asked of the names (that the constants are
  declared, that the parameters are the declaration's) is decided over the representation of
  terms (\<open>cexpr\<close>) through a table, each subterm once, as terms from outside are converted
  (\<open>cexpr_of_w_m\<close>): a truth value for a subterm, not its names (a list of them without repetitions
  for every subterm took minutes for a proof of 360000 nodes with some hundred constants). The
  table is that of one question: it is made where the question is asked of a term.
\<close>
definition cconsts_all_m :: "(cexpr, bool) smemo_tab \<Rightarrow> (name \<Rightarrow> bool) \<Rightarrow> cexpr \<Rightarrow> bool" where
  "cconsts_all_m T P c = list_all P (econsts (erase c))"

lemma cconsts_all_m_code [code]:
  "cconsts_all_m T P c = smemo T (chash c) (\<lambda>c. case c of
      XConst n us \<Rightarrow> P n
    | XApp i f a \<Rightarrow> cconsts_all_m T P f \<and> cconsts_all_m T P a
    | XLam i A b \<Rightarrow> cconsts_all_m T P A \<and> cconsts_all_m T P b
    | XPi i A b \<Rightarrow> cconsts_all_m T P A \<and> cconsts_all_m T P b
    | XLet i A v b nd \<Rightarrow> cconsts_all_m T P A \<and> cconsts_all_m T P v \<and> cconsts_all_m T P b
    | XProj i S k e \<Rightarrow> cconsts_all_m T P e
    | _ \<Rightarrow> True) c"
  by (cases c) (simp_all add: smemo_def cconsts_all_m_def)

definition cparams_all_m :: "(cexpr, bool) smemo_tab \<Rightarrow> (name \<Rightarrow> bool) \<Rightarrow> cexpr \<Rightarrow> bool" where
  "cparams_all_m T P c = list_all P (eparams (erase c))"

lemma cparams_all_m_code [code]:
  "cparams_all_m T P c = smemo T (chash c) (\<lambda>c. case c of
      XSort l \<Rightarrow> list_all P (lparams l)
    | XConst n us \<Rightarrow> list_all P (concat (map lparams us))
    | XApp i f a \<Rightarrow> cparams_all_m T P f \<and> cparams_all_m T P a
    | XLam i A b \<Rightarrow> cparams_all_m T P A \<and> cparams_all_m T P b
    | XPi i A b \<Rightarrow> cparams_all_m T P A \<and> cparams_all_m T P b
    | XLet i A v b nd \<Rightarrow> cparams_all_m T P A \<and> cparams_all_m T P v \<and> cparams_all_m T P b
    | XProj i S k e \<Rightarrow> cparams_all_m T P e
    | _ \<Rightarrow> True) c"
  by (cases c) (simp_all add: smemo_def cparams_all_m_def)

lemma cnofv_erase: "nofv (erase c) = (case c of
      XFVar x \<Rightarrow> False
    | XApp i f a \<Rightarrow> nofv (erase f) \<and> nofv (erase a)
    | XLam i A b \<Rightarrow> nofv (erase A) \<and> nofv (erase b)
    | XPi i A b \<Rightarrow> nofv (erase A) \<and> nofv (erase b)
    | XLet i A v b nd \<Rightarrow> nofv (erase A) \<and> nofv (erase v) \<and> nofv (erase b)
    | XProj i S k e \<Rightarrow> nofv (erase e)
    | _ \<Rightarrow> True)"
  by (cases c) simp_all

definition cnofv_m :: "(cexpr, bool) smemo_tab \<Rightarrow> cexpr \<Rightarrow> bool" where
  "cnofv_m T c = nofv (erase c)"

lemma cnofv_m_code [code]:
  "cnofv_m T c = smemo T (chash c) (\<lambda>c. case c of
      XFVar x \<Rightarrow> False
    | XApp i f a \<Rightarrow> cnofv_m T f \<and> cnofv_m T a
    | XLam i A b \<Rightarrow> cnofv_m T A \<and> cnofv_m T b
    | XPi i A b \<Rightarrow> cnofv_m T A \<and> cnofv_m T b
    | XLet i A v b nd \<Rightarrow> cnofv_m T A \<and> cnofv_m T v \<and> cnofv_m T b
    | XProj i S k e \<Rightarrow> cnofv_m T e
    | _ \<Rightarrow> True) c"
  unfolding smemo_def cnofv_m_def by (rule cnofv_erase)

definition tconsts_all :: "(name \<Rightarrow> bool) \<Rightarrow> tm \<Rightarrow> bool" where
  "tconsts_all P t = list_all P (tconsts t)"

definition tparams_all :: "(name \<Rightarrow> bool) \<Rightarrow> tm \<Rightarrow> bool" where
  "tparams_all P t = list_all P (tparams t)"

lemma tconsts_all_code [code]: "tconsts_all P t = cconsts_all_m SMemo_Tab P (ctm t)"
  by (simp add: tconsts_all_def cconsts_all_m_def tconsts.rep_eq)

lemma tparams_all_code [code]: "tparams_all P t = cparams_all_m SMemo_Tab P (ctm t)"
  by (simp add: tparams_all_def cparams_all_m_def tparams.rep_eq)

lemma tnofv_code [code]: "tnofv t = cnofv_m SMemo_Tab (ctm t)"
  by (simp add: cnofv_m_def tnofv.rep_eq)

lemma ok1_code [code]:
  "ok1 C d = (case d of (c, ps, ty, v, h) \<Rightarrow>
     s_const C c = None \<and>
     tconsts_all (\<lambda>x. s_const C x \<noteq> None) v \<and>
     tconsts_all (\<lambda>x. s_const C x \<noteq> None) ty \<and>
     tparams_all (\<lambda>p. p \<in> list.set ps) v \<and>
     tparams_all (\<lambda>p. p \<in> list.set ps) ty \<and>
     tnofv v \<and> tnofv ty \<and> s_value_ok C v ty)"
  by (auto simp: ok1_def tconsts_all_def tparams_all_def split: prod.splits)

lemma ok_ax_code [code]:
  "ok_ax C d = (case d of (c, ps, ty) \<Rightarrow>
     s_const C c = None \<and> tconsts_all (\<lambda>x. s_const C x \<noteq> None) ty)"
  by (auto simp: ok_ax_def tconsts_all_def split: prod.splits)

section \<open>Other functions on terms as trees\<close>

text \<open>
  What else was defined on expressions and reached in code by turning a term back into one
  (\<open>erase\<close>, found by looking through the generated code): the number of leading binders of a
  value or a type and the head of a result type, which are asked for whenever a recorded body is
  looked up or a constructor is recognised, and the checks of a structure's types. In code they
  go down the binders of the representation of terms and leave the rest alone.
\<close>
primrec clams :: "cexpr \<Rightarrow> nat" where
  "clams (XBVar i) = 0"
| "clams (XFVar x) = 0"
| "clams (XSort l) = 0"
| "clams (XConst n us) = 0"
| "clams (XApp i f a) = 0"
| "clams (XLam i A b) = Suc (clams b)"
| "clams (XPi i A b) = 0"
| "clams (XLet i A v b nd) = 0"
| "clams (XLit l) = 0"
| "clams (XProj i S k e) = 0"

lemma clams_erase: "elams (erase c) = clams c"
  by (induction c) simp_all

lemma tlams_code [code]: "tlams t = clams (ctm t)"
  by (simp add: tlams.rep_eq clams_erase[symmetric])

primrec carity :: "cexpr \<Rightarrow> nat" where
  "carity (XBVar i) = 0"
| "carity (XFVar x) = 0"
| "carity (XSort l) = 0"
| "carity (XConst n us) = 0"
| "carity (XApp i f a) = 0"
| "carity (XLam i A b) = 0"
| "carity (XPi i A b) = Suc (carity b)"
| "carity (XLet i A v b nd) = 0"
| "carity (XLit l) = 0"
| "carity (XProj i S k e) = 0"

lemma carity_erase: "arity (erase c) = carity c"
  by (induction c) simp_all

lemma tarity_code [code]: "tarity t = carity (ctm t)"
  by (simp add: tarity.rep_eq carity_erase[symmetric])

primrec cres_head :: "cexpr \<Rightarrow> name option" where
  "cres_head (XBVar i) = None"
| "cres_head (XFVar x) = None"
| "cres_head (XSort l) = None"
| "cres_head (XConst n us) = Some n"
| "cres_head (XApp i f a) = cres_head f"
| "cres_head (XLam i A b) = None"
| "cres_head (XPi i A b) = cres_head b"
| "cres_head (XLet i A v b nd) = None"
| "cres_head (XLit l) = None"
| "cres_head (XProj i S k e) = None"

lemma cres_head_erase: "eres_head (erase c) = cres_head c"
  by (induction c) simp_all

lemma tres_head_code [code]: "tres_head t = cres_head (ctm t)"
  by (simp add: tres_head.rep_eq cres_head_erase[symmetric])

text \<open>What is left of a type after its first binders: only that is turned into an expression.\<close>
primrec cskip :: "cexpr \<Rightarrow> nat \<Rightarrow> cexpr" where
  "cskip (XBVar i) n = XBVar i"
| "cskip (XFVar x) n = XFVar x"
| "cskip (XSort l) n = XSort l"
| "cskip (XConst c us) n = XConst c us"
| "cskip (XApp i f a) n = XApp i f a"
| "cskip (XLam i A b) n = XLam i A b"
| "cskip (XPi i A b) n = (if n = 0 then XPi i A b else cskip b (n - 1))"
| "cskip (XLet i A v b nd) n = XLet i A v b nd"
| "cskip (XLit l) n = XLit l"
| "cskip (XProj i S k e) n = XProj i S k e"

lemma cskip_erase: "erase (cskip c n) = skip (erase c) n"
  by (induction c arbitrary: n) (case_tac [!] n, simp_all)

lemma tskip_code [code]: "tskip t n = erase (cskip (ctm t) n)"
  by (simp add: tskip.rep_eq cskip_erase)

definition ctele_eq :: "nat \<Rightarrow> cexpr \<Rightarrow> cexpr \<Rightarrow> bool" where
  "ctele_eq n a b = tele_eq n (erase a) (erase b)"

lemma ctele_eq_code [code]:
  "ctele_eq n a b = (if n = 0 then True else
     case a of XPi i A B \<Rightarrow> (case b of XPi i' A' B' \<Rightarrow> erase A = erase A' \<and> ctele_eq (n - 1) B B' | _ \<Rightarrow> False)
     | _ \<Rightarrow> False)"
  by (cases n; cases a; cases b) (simp_all add: ctele_eq_def)

lemma ttele_eq_code [code]: "ttele_eq n a b = ctele_eq n (ctm a) (ctm b)"
  by (simp add: ttele_eq.rep_eq ctele_eq_def)

definition cgood :: "senv \<Rightarrow> name list \<Rightarrow> cexpr \<Rightarrow> bool" where
  "cgood C ps c = good C ps (erase c)"

lemma cgood_code [code]:
  "cgood C ps c = (cconsts_all_m SMemo_Tab (\<lambda>x. s_const C x \<noteq> None) c \<and>
     cparams_all_m SMemo_Tab (\<lambda>p. p \<in> list.set ps) c \<and> cnofv_m SMemo_Tab c)"
  by (simp add: cgood_def good_def cconsts_all_m_def cparams_all_m_def cnofv_m_def)

definition ctele_good :: "senv \<Rightarrow> name list \<Rightarrow> cexpr \<Rightarrow> nat \<Rightarrow> bool" where
  "ctele_good C ps c n = tele_all (good C ps) (erase c) n"

lemma ctele_good_code [code]:
  "ctele_good C ps c n = (if n = 0 then True else
     case c of XPi i A B \<Rightarrow> cgood C ps A \<and> ctele_good C ps B (n - 1) | _ \<Rightarrow> True)"
  by (cases n; cases c) (simp_all add: ctele_good_def cgood_def)

lemma list_all_tconsts: "list_all P (tconsts t) = tconsts_all P t"
  by (simp add: tconsts_all_def)

lemma ttele_good_c: "ttele_all (good C ps) t n = ctele_good C ps (ctm t) n"
  by (simp add: ttele_all.rep_eq ctele_good_def)

lemma ok_struct_code [code]:
  "ok_struct C d = (case d of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     S \<noteq> ctor \<and> s_const C S = None \<and> s_const C ctor = None \<and>
     np + nf \<le> carity (ctm cty) \<and> ctele_good C ps (ctm cty) (np + nf) \<and>
     tconsts_all (\<lambda>x. s_const C x \<noteq> None) tyS \<and>
     tconsts_all (\<lambda>x. s_const C x \<noteq> None \<or> x = S) cty \<and>
     ctele_eq np (ctm tyS) (ctm cty) \<and>
     tskip cty (np + nf) = mkApps (Const S (map level.Param ps)) (map BVar (rev [nf..<nf + np])) \<and>
     (case tskip tyS np of
        Sort l \<Rightarrow> (nf = 0 \<or> equivL_dec (level.Max (level.Succ level.Zero) l) l) \<and>
          tele_ok C l nf (np + nf) cnil cty
      | _ \<Rightarrow> False))"
  by (simp only: ok_struct_def list_all_tconsts ttele_good_c tarity_code ttele_eq_code)

lemma ok_lit_code [code]:
  "ok_lit C D = (case s_defn C D of
      Some (ps, v, h) \<Rightarrow> (case lit_data v of
          Some (xs, As, t) \<Rightarrow>
            list_all (\<lambda>u. tconsts_all (\<lambda>x. s_const C x \<noteq> None) u) (t # As) \<and> s_lit_ok C v
        | None \<Rightarrow> False)
    | None \<Rightarrow> False)"
  by (simp only: ok_lit_def list_all_tconsts cong: option.case_cong)

section \<open>A theorem, checked\<close>

text \<open>The statement is a proposition.\<close>
definition s_prop_ok :: "senv \<Rightarrow> tm \<Rightarrow> bool" where
  "s_prop_ok C ty \<equiv>
     (case schk C (RSort cnil ty) of Some (PLvl u) \<Rightarrow> equivL_dec u level.Zero | _ \<Rightarrow> False)"

lemma (in smodel) s_prop_ok_sound:
  assumes "s_prop_ok C ty"
  shows "sem M \<sigma> \<rho> ty \<in> elts Props"
proof -
  from assms obtain u where u: "schk C (RSort cnil ty) = Some (PLvl u)"
    and z: "equivL_dec u level.Zero"
    by (auto simp: s_prop_ok_def split: option.splits resp.splits)
  from equivL_dec_sound[OF z] have "evalL \<sigma> u = 0" by (simp add: equivL_def)
  moreover from schk_sound[OF u] have "sem M \<sigma> \<rho> ty \<in> elts (sortV (evalL \<sigma> u))" by simp
  ultimately show ?thesis by (simp add: sortV_def)
qed

text \<open>The statement \<open>(c, ps, ty)\<close> with the proof \<open>v\<close>.\<close>
definition ok_thm :: "senv \<Rightarrow> adecl \<Rightarrow> tm \<Rightarrow> bool" where
  "ok_thm C d v = (case d of (c, ps, ty) \<Rightarrow> ok1 C (c, ps, ty, v, None) \<and> s_prop_ok C ty)"

theorem inv_thm:
  assumes inv: "inv M C" and ok: "ok_thm C d v"
  shows "inv (add_ax M d) (ext_ax C d)"
proof -
  obtain c ps ty where d: "d = (c, ps, ty)" by (cases d)
  from ok d have ok1: "ok1 C (c, ps, ty, v, None)" and pr: "s_prop_ok C ty"
    by (simp_all add: ok_thm_def)
  from inv have sm: "smodel M C" by (rule inv_smodel)
  from ok1 have "ok_ax C d"
    by (simp add: ok1_def ok_ax_def d)
  moreover have "0 \<in> elts (sem M \<sigma> \<rho> (snd (snd d)))" for \<sigma> \<rho>
  proof -
    from ok1 have "s_value_ok C v ty" by (simp add: ok1_def)
    from smodel.s_value_ok_sound[OF sm this]
    have "sem M \<sigma> \<rho> v \<in> elts (sem M \<sigma> \<rho> ty)" .
    moreover from smodel.s_prop_ok_sound[OF sm pr] have "sem M \<sigma> \<rho> ty \<in> elts Props" .
    ultimately show ?thesis by (auto simp: d)
  qed
  ultimately show ?thesis using inv by (intro inv_ax')
qed

section \<open>Entries\<close>

text \<open>
  What an environment is extended by: a definition or structure, a theorem's statement, or a
  rule by an equation (\<open>ext_rule\<close>), which changes nothing in the model.
\<close>
datatype entry = EItem item | EThm adecl | ERule name nat name nat name

primrec ext_entry :: "senv \<Rightarrow> entry \<Rightarrow> senv" where
  "ext_entry C (EItem i) = ext_item C i"
| "ext_entry C (EThm d) = ext_ax C d"
| "ext_entry C (ERule R n c np E) = ext_rule C R n c np E"

primrec add_entry :: "model \<Rightarrow> entry \<Rightarrow> model" where
  "add_entry M (EItem i) = add_item M i"
| "add_entry M (EThm d) = add_ax M d"
| "add_entry M (ERule R n c np E) = M"

text \<open>
  Entries check, one after the other, with the proofs \<open>ps\<close> of the theorems among them, in
  order. Only this takes the proofs.
\<close>
fun ok_entries :: "senv \<Rightarrow> entry list \<Rightarrow> tm list \<Rightarrow> bool" where
  "ok_entries C [] ps = True"
| "ok_entries C (EItem i # es) ps = (ok_item C i \<and> ok_entries (ext_item C i) es ps)"
| "ok_entries C (EThm d # es) (p # ps) = (ok_thm C d p \<and> ok_entries (ext_ax C d) es ps)"
| "ok_entries C (EThm d # es) [] = False"
| "ok_entries C (ERule R n c np E # es) ps = ok_entries (ext_rule C R n c np E) es ps"

theorem inv_entries:
  "inv M C \<Longrightarrow> ok_entries C es ps \<Longrightarrow> inv (foldl add_entry M es) (foldl ext_entry C es)"
proof (induction C es ps arbitrary: M rule: ok_entries.induct)
  case (2 C i es ps)
  from "2.prems" inv_items[of M C "[i]"] have "inv (add_item M i) (ext_item C i)" by simp
  with "2.IH"[OF this] "2.prems" show ?case by simp
next
  case (3 C d es p ps)
  from "3.prems" inv_thm[of M C d p] have "inv (add_ax M d) (ext_ax C d)" by simp
  with "3.IH"[OF this] "3.prems" show ?case by simp
next
  case (5 C R n c np E es ps)
  from "5.prems" inv_rule[of M C R n c np E] have "inv M (ext_rule C R n c np E)" by simp
  with "5.IH"[OF this] "5.prems" show ?case by simp
qed simp_all

text \<open>
  Which of the candidates check, each on top of the ones before it that do. A candidate that
  does not is to be left out, and so is then whatever depends on it.
\<close>
fun accepted :: "senv \<Rightarrow> entry list \<Rightarrow> tm list \<Rightarrow> bool list" where
  "accepted C [] ps = []"
| "accepted C (EItem i # es) ps =
     (if ok_item C i then True # accepted (ext_item C i) es ps else False # accepted C es ps)"
| "accepted C (EThm d # es) (p # ps) =
     (if ok_thm C d p then True # accepted (ext_ax C d) es ps else False # accepted C es ps)"
| "accepted C (EThm d # es) [] = False # accepted C es []"
| "accepted C (ERule R n c np E # es) ps =
     (case s_const C E of
        Some x \<Rightarrow> True # accepted (ext_rule C R n c np E) es ps
      | None \<Rightarrow> False # accepted C es ps)"

section \<open>Without proofs\<close>

text \<open>
  Entries check apart from the proofs of the theorems among them: definitions and structures as
  before, and the statement of a theorem is a proposition. This is what is evaluated when the
  proofs of a module are skipped; that there are proofs is then an assumption
  (\<open>inv_entries_ex\<close>), which \<open>lean_module.ML\<close> takes from an oracle.
\<close>
fun ok_stmts :: "senv \<Rightarrow> entry list \<Rightarrow> bool" where
  "ok_stmts C [] = True"
| "ok_stmts C (EItem i # es) = (ok_item C i \<and> ok_stmts (ext_item C i) es)"
| "ok_stmts C (EThm d # es) =
     (ok_ax C d \<and> s_prop_ok C (snd (snd d)) \<and> ok_stmts (ext_ax C d) es)"
| "ok_stmts C (ERule R n c np E # es) = ok_stmts (ext_rule C R n c np E) es"

fun accepted_stmts :: "senv \<Rightarrow> entry list \<Rightarrow> bool list" where
  "accepted_stmts C [] = []"
| "accepted_stmts C (EItem i # es) =
     (if ok_item C i then True # accepted_stmts (ext_item C i) es
      else False # accepted_stmts C es)"
| "accepted_stmts C (EThm d # es) =
     (if ok_ax C d \<and> s_prop_ok C (snd (snd d)) then True # accepted_stmts (ext_ax C d) es
      else False # accepted_stmts C es)"
| "accepted_stmts C (ERule R n c np E # es) =
     (case s_const C E of
        Some x \<Rightarrow> True # accepted_stmts (ext_rule C R n c np E) es
      | None \<Rightarrow> False # accepted_stmts C es)"

theorem inv_entries_ex:
  "inv M C \<Longrightarrow> \<exists>ps. ok_entries C es ps \<Longrightarrow>
    inv (foldl add_entry M es) (foldl ext_entry C es)"
  by (auto intro: inv_entries)

text \<open>The elements of a list that are marked.\<close>
fun pick :: "bool list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "pick (b # bs) (x # xs) = (if b then x # pick bs xs else pick bs xs)"
| "pick _ _ = []"

end

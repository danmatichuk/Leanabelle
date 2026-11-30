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

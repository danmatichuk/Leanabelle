theory Code_Senv_Mapping
  imports CIC_Port "HOL-Library.RBT_Mapping"
begin

text \<open>
  Environments in generated code. The tables of an environment (\<open>senv\<close>) are functions, and an
  environment is extended by updating them; as generated code that is one closure for every
  declaration, and looking up a constant goes through all of them. Here an environment is
  represented by search trees with the names as keys (\<open>Senv\<close>, a constructor for code only;
  its last argument is the rest of the record, as code needs a constructor of the record type
  in general),
  and the functions that make and extend environments are given equations for that
  representation. Nothing changes in the logic; this theory is for whoever evaluates with
  large environments (the module chain), and need not be imported otherwise.
\<close>

definition Senv ::
  "(String.literal, name list \<times> tm) mapping \<Rightarrow> (String.literal, name list \<times> tm \<times> nat) mapping \<Rightarrow>
   (String.literal, name \<times> nat \<times> nat) mapping \<Rightarrow> (String.literal, natop) mapping \<Rightarrow>
   (String.literal, nat \<times> (name \<times> nat \<times> name) list) mapping \<Rightarrow> 'z \<Rightarrow> 'z senv_scheme" where
  "Senv c d s n r z = \<lparr>
     s_const = (\<lambda>x. Mapping.lookup c (name_lit x)),
     s_defn = (\<lambda>x. Mapping.lookup d (name_lit x)),
     s_struct = (\<lambda>x. Mapping.lookup s (name_lit x)),
     s_natop = (\<lambda>x. Mapping.lookup n (name_lit x)),
     s_rule = (\<lambda>x. Mapping.lookup r (name_lit x)), \<dots> = z\<rparr>"

code_datatype Senv

lemma Senv_sel [code]:
  "s_const (Senv c d s n r z) x = Mapping.lookup c (name_lit x)"
  "s_defn (Senv c d s n r z) x = Mapping.lookup d (name_lit x)"
  "s_struct (Senv c d s n r z) x = Mapping.lookup s (name_lit x)"
  "s_natop (Senv c d s n r z) x = Mapping.lookup n (name_lit x)"
  "s_rule (Senv c d s n r z) x = Mapping.lookup r (name_lit x)"
  by (simp_all add: Senv_def)

lemma upd_lookup:
  "(\<lambda>x. Mapping.lookup (Mapping.update (name_lit k) v m) (name_lit x)) =
   (\<lambda>x. Mapping.lookup m (name_lit x))(k \<mapsto> v)"
  by (rule HOL.ext) (simp add: lookup_update' name_eq_iff)

lemma ext1_Senv [code]:
  "ext1 (Senv c d s n r z) dd = (case dd of (cn, ps, ty, v, h) \<Rightarrow>
     Senv (Mapping.update (name_lit cn) (ps, ty) c)
       (case h of Some k \<Rightarrow> Mapping.update (name_lit cn) (ps, v, k) d | None \<Rightarrow> d) s n r z)"
  by (auto simp: ext1_def Senv_def upd_lookup split: prod.splits option.splits)

lemma ext_struct_Senv [code]:
  "ext_struct (Senv c d s n r z) dd = (case dd of (S, ctor, ps, tyS, cty, np, nf) \<Rightarrow>
     Senv (Mapping.update (name_lit ctor) (ps, cty) (Mapping.update (name_lit S) (ps, tyS) c)) d
       (Mapping.update (name_lit S) (ctor, np, nf) s) n r z)"
  by (auto simp: ext_struct_def Senv_def upd_lookup split: prod.splits)

lemma ext_ax_Senv [code]:
  "ext_ax (Senv c d s n r z) dd = (case dd of (cn, ps, ty) \<Rightarrow>
     Senv (Mapping.update (name_lit cn) (ps, ty) c) d s n r z)"
  by (auto simp: ext_ax_def Senv_def upd_lookup split: prod.splits)

lemma ext_natop_Senv [code]:
  "ext_natop (Senv c d s n r z) cn opn = Senv c d s (Mapping.update (name_lit cn) opn n) r z"
  by (simp add: ext_natop_def Senv_def upd_lookup)

lemma ext_rule_Senv [code]:
  "ext_rule (Senv c d s n r z) R k cn np E =
     (let rs = (case Mapping.lookup r (name_lit R) of
            Some (k', rs) \<Rightarrow> if k' = k then rs else [] | None \<Rightarrow> []);
          old = (case Mapping.lookup r (name_lit cn) of Some x \<Rightarrow> x | None \<Rightarrow> (0, []))
      in Senv c d s n
        (Mapping.update (name_lit R) (k, (cn, np, E) # rs) (Mapping.update (name_lit cn) old r)) z)"
  by (simp add: ext_rule_def Senv_def upd_lookup Let_def)

lemma map_of_lit:
  "map_of (map (\<lambda>(k, v). (name_lit k, v)) xs) (name_lit x) = map_of xs x"
  by (induction xs) (auto simp: name_eq_iff)

lemma base_senv_Senv [code]:
  "base_senv = Senv
     (Mapping.of_alist (map (\<lambda>(k, v). (name_lit k, v)) [
       ((Name STR ''Nat''), ([], the_tm nat_ty)), ((Name STR ''Nat.zero''), ([], the_tm zero_ty)),
       ((Name STR ''Nat.succ''), ([], the_tm succ_ty)), ((Name STR ''Nat.rec''), ([(Name STR ''u'')], the_tm natrec_ty)),
       ((Name STR ''Eq''), ([(Name STR ''u_1'')], the_tm eq_ty)), ((Name STR ''Eq.refl''), ([(Name STR ''u_1'')], the_tm eqrefl_ty)),
       ((Name STR ''Eq.rec''), ([(Name STR ''u''), (Name STR ''u_1'')], the_tm eqrec_ty))]))
     Mapping.empty Mapping.empty Mapping.empty Mapping.empty ()"
  unfolding base_senv_def Senv_def
  by (simp only: lookup_of_alist map_of_lit Mapping.lookup_empty)

end

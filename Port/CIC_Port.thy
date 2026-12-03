theory CIC_Port
  imports CIC_Tm_Code CIC_Model.CIC_Struct_Ext
begin

text \<open>
  The starting point for porting: the environment that declares \<open>Nat\<close> and \<open>Eq\<close>, its model,
  and what a checked list of definitions and theorems on top of it gives.
\<close>

lemma Rep_the_tm: "lcAt 0 e \<Longrightarrow> Rep_tm (the_tm e) = e"
  using tm_of.rep_eq[of e] by (auto simp: the_tm_def split: option.splits)

definition base_senv :: senv where
  "base_senv = \<lparr>
     s_const = map_of [
       ((Name STR ''Nat''), ([], the_tm nat_ty)), ((Name STR ''Nat.zero''), ([], the_tm zero_ty)),
       ((Name STR ''Nat.succ''), ([], the_tm succ_ty)), ((Name STR ''Nat.rec''), ([(Name STR ''u'')], the_tm natrec_ty)),
       ((Name STR ''Eq''), ([(Name STR ''u_1'')], the_tm eq_ty)), ((Name STR ''Eq.refl''), ([(Name STR ''u_1'')], the_tm eqrefl_ty)),
       ((Name STR ''Eq.rec''), ([(Name STR ''u''), (Name STR ''u_1'')], the_tm eqrec_ty))],
     s_defn = Map.empty, s_struct = Map.empty, s_natop = Map.empty,
     s_rule = Map.empty, s_litdef = Map.empty\<rparr>"

definition base_model :: model where
  "base_model = \<lparr>
     m_const = (\<lambda>c ns.
       if c = (Name STR ''Nat'') then \<omega> else if c = (Name STR ''Nat.zero'') then 0 else if c = (Name STR ''Nat.succ'') then succV
       else if c = (Name STR ''Nat.rec'') then natrecV (hd ns) else if c = (Name STR ''Eq'') then eqV (hd ns)
       else if c = (Name STR ''Eq.refl'') then 0 else if c = (Name STR ''Eq.rec'') then eqrecV (hd ns) (hd (tl ns))
       else 0),
     m_proj = (\<lambda>_. projV),
     m_lit = (\<lambda>l. case l of literal.Nat n \<Rightarrow> ord_of_nat n | _ \<Rightarrow> 0)\<rparr>"

lemma base_dom: "s_const base_senv c = Some x \<Longrightarrow> c \<in> base_names"
  by (auto simp: base_senv_def base_names_def split: if_splits)

lemma base_tys_lc:
  "lcAt 0 nat_ty" "lcAt 0 zero_ty" "lcAt 0 succ_ty" "lcAt 0 natrec_ty"
  "lcAt 0 eq_ty" "lcAt 0 eqrefl_ty" "lcAt 0 eqrec_ty"
  by (simp_all add: nat_ty_def zero_ty_def succ_ty_def natrec_ty_def eq_ty_def eqrefl_ty_def
      eqrec_ty_def)

theorem inv_base: "inv base_model base_senv"
  unfolding inv_def
proof (intro conjI)
  show "base_vals base_model"
    by (simp add: base_vals_def base_model_def)
  show "base_env base_senv"
    by (simp add: base_env_def has_type_def base_senv_def Rep_the_tm base_tys_lc)
  show "defs_ok base_model base_senv"
    unfolding defs_ok_def using base_dom by (auto simp: base_senv_def)
  show "closed_env base_senv"
    unfolding closed_env_def using base_dom by (auto simp: base_senv_def)
  show "structs_ok base_model base_senv"
    by (simp add: structs_ok_def base_model_def base_senv_def)
  show "natops_ok base_model base_senv"
    by (simp add: natops_ok_def base_senv_def)
  show "lits_closed base_senv"
    by (simp add: lits_closed_def base_senv_def)
  show "lits_ok base_model base_senv"
    by (simp add: lits_ok_def base_senv_def)
qed

theorem inv_port:
  "ok_all base_senv ds \<Longrightarrow> inv (foldl add1 base_model ds) (foldl ext1 base_senv ds)"
  by (rule inv_all[OF inv_base])

theorem inv_port_items:
  "ok_items base_senv is \<Longrightarrow> inv (foldl add_item base_model is) (foldl ext_item base_senv is)"
  by (rule inv_items[OF inv_base])

text \<open>What the invariant says about a constant without universe parameters.\<close>

lemma defs_okD1:
  "defs_ok M C \<Longrightarrow> s_const C c = Some (ps, \<tau>) \<Longrightarrow> c \<notin> base_names \<Longrightarrow> length us = length ps \<Longrightarrow>
   m_const M c (map (evalL \<sigma>) us) \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> \<tau>)"
  unfolding defs_ok_def by blast

lemma defs_okD2:
  "defs_ok M C \<Longrightarrow> s_defn C c = Some (ps, v, h) \<Longrightarrow> length us = length ps \<Longrightarrow>
   m_const M c (map (evalL \<sigma>) us) = sem M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> v"
  unfolding defs_ok_def by blast

lemma inv_const:
  assumes "inv M C" "s_const C c = Some ([], ty)" "c \<notin> base_names"
  shows "m_const M c [] \<in> elts (sem M \<sigma> \<rho> ty)"
proof -
  from assms(1) have "defs_ok M C" by (simp add: inv_def)
  from defs_okD1[OF this assms(2,3), where us = "[]" and \<sigma> = \<sigma> and \<rho> = \<rho>]
  show ?thesis by (simp add: inst_params_def)
qed

lemma inv_defn:
  assumes "inv M C" "s_defn C c = Some ([], v, h)"
  shows "m_const M c [] = sem M \<sigma> \<rho> v"
proof -
  from assms(1) have "defs_ok M C" by (simp add: inv_def)
  from defs_okD2[OF this assms(2), where us = "[]" and \<sigma> = \<sigma> and \<rho> = \<rho>]
  show ?thesis by (simp add: inst_params_def)
qed

lemma inv_base_vals: "inv M C \<Longrightarrow> base_vals M"
  by (simp add: inv_def)

text \<open>A declaration of the importer, with its universe parameters and height from the environment.\<close>
definition ddecl_of :: "cenv \<Rightarrow> decl \<Rightarrow> ddecl" where
  "ddecl_of C d = (case d of (nm, ty, v) \<Rightarrow>
     (nm, (case c_const C nm of Some (ps, _) \<Rightarrow> ps | None \<Rightarrow> []), the_tm ty,
      the_tm (case v of Some v \<Rightarrow> v | None \<Rightarrow> Sort level.Zero),
      map_option (\<lambda>(ps, v, h). h) (c_defn C nm)))"

text \<open>
  The same for a list of definitions and structures. Of the declarations without a body:
  \<^item> one that has an implementation is a definition (this also overrides a body that Lean
    gives, as for the projections of structures in \<open>Prop\<close>): the body is that of the declaration
    \<open>Impl.c\<close> for a constant \<open>c\<close>, with the prefix removed from the constants in it (this is how
    inductive types other than \<open>Nat\<close>, \<open>Eq\<close> and structures come in: their constants are
    implemented on the Lean side, and the implementation is checked against Lean's types here);
  \<^item> a declaration \<open>Impl.c\<close> itself is dropped if there is a constant \<open>c\<close>; otherwise it is an
    auxiliary declaration that Lean made, and is kept under the name without the prefix;
  \<^item> a structure is kept, with its constructor;
  \<^item> the rest is dropped: \<open>Nat\<close> and \<open>Eq\<close> are in the base, recursors of structures are not
    modelled, and axioms are added separately.
\<close>
primrec rename_consts :: "(name \<Rightarrow> name) \<Rightarrow> expr \<Rightarrow> expr" where
  "rename_consts f (BVar i) = BVar i"
| "rename_consts f (FVar x) = FVar x"
| "rename_consts f (Sort l) = Sort l"
| "rename_consts f (Const c us) = Const (f c) us"
| "rename_consts f (App a b) = App (rename_consts f a) (rename_consts f b)"
| "rename_consts f (Lam a b) = Lam (rename_consts f a) (rename_consts f b)"
| "rename_consts f (ForallE a b) = ForallE (rename_consts f a) (rename_consts f b)"
| "rename_consts f (LetE a b c nd) = LetE (rename_consts f a) (rename_consts f b) (rename_consts f c) nd"
| "rename_consts f (Lit l) = Lit l"
| "rename_consts f (Proj S i e) = Proj (f S) i (rename_consts f e)"

definition is_impl :: "name \<Rightarrow> bool" where
  "is_impl c \<equiv> take 5 (String.explode (name_lit c)) = ''Impl.''"

definition unimpl :: "name \<Rightarrow> name" where
  "unimpl c = (if is_impl c then Name (String.implode (drop 5 (String.explode (name_lit c)))) else c)"

definition impl_name :: "name \<Rightarrow> name" where
  "impl_name c = Name (STR ''Impl.'' + name_lit c)"

definition item_of :: "cenv \<Rightarrow> (name \<rightharpoonup> expr) \<Rightarrow> decl \<Rightarrow> item option" where
  "item_of C bodies d = (case d of (nm, ty, v) \<Rightarrow>
     if is_impl nm \<and> c_const C (unimpl nm) \<noteq> None then None
     else (case (bodies (impl_name nm), c_const C nm) of
        (Some body, Some (ps, _)) \<Rightarrow>
          Some (Def (nm, ps, the_tm ty, the_tm (rename_consts unimpl body),
            map_option (\<lambda>(ps, v, h). h) (c_defn C (impl_name nm))))
      | _ \<Rightarrow> (case v of
          Some v \<Rightarrow> Some (Def (unimpl nm, (case c_const C nm of Some (ps, _) \<Rightarrow> ps | None \<Rightarrow> []),
            the_tm (rename_consts unimpl ty), the_tm (rename_consts unimpl v),
            map_option (\<lambda>(ps, v, h). h) (c_defn C nm)))
        | None \<Rightarrow> (case c_struct C nm of
            Some (ctor, np, nf) \<Rightarrow> (case (c_const C nm, c_const C ctor) of
                (Some (ps, _), Some (_, cty)) \<Rightarrow>
                  Some (Struct (nm, ctor, ps, the_tm ty, the_tm cty, np, nf))
              | _ \<Rightarrow> None)
          | None \<Rightarrow> None))))"

text \<open>The items of the declarations \<open>ds\<close>, with implementations taken from \<open>all\<close>.\<close>
definition items_from :: "cenv \<Rightarrow> decl list \<Rightarrow> decl list \<Rightarrow> item list" where
  "items_from C all ds =
     List.map_filter (item_of C (map_of (List.map_filter (\<lambda>(nm, ty, v). map_option (Pair nm) v) all))) ds"

definition items_of :: "cenv \<Rightarrow> decl list \<Rightarrow> item list" where
  "items_of C ds = items_from C ds ds"

text \<open>
  Ordering items by dependency: implementations may use constants that the export lists later.
  The result is the items that can be added on top of the constants \<open>D\<close>, in a possible order,
  and the rest (for example, what depends on an axiom that is not in \<open>D\<close>).
\<close>
fun item_names :: "item \<Rightarrow> name list" where
  "item_names (Def (c, _)) = [c]"
| "item_names (Struct (S, ctor, _)) = [S, ctor]"

fun item_deps :: "item \<Rightarrow> name list" where
  "item_deps (Def (c, ps, ty, v, h)) = tconsts ty @ tconsts v"
| "item_deps (Struct (S, ctor, ps, tyS, cty, np, nf)) = tconsts tyS @ filter (\<lambda>x. x \<noteq> S) (tconsts cty)"

fun sort_items :: "nat \<Rightarrow> name list \<Rightarrow> item list \<Rightarrow> item list \<times> item list" where
  "sort_items fuel D pend =
     (case partition (\<lambda>i. list_all (\<lambda>c. c \<in> list.set D) (item_deps i)) pend of
        (ready, rest) \<Rightarrow>
          if ready = [] \<or> fuel = 0 then ([], pend)
          else (case sort_items (fuel - 1) (concat (map item_names ready) @ D) rest of
                  (others, left) \<Rightarrow> (ready @ others, left)))"

declare sort_items.simps [simp del]

definition base_name_list :: "name list" where
  "base_name_list = [(Name STR ''Nat''), (Name STR ''Nat.zero''), (Name STR ''Nat.succ''), (Name STR ''Nat.rec''), (Name STR ''Eq''), (Name STR ''Eq.refl''), (Name STR ''Eq.rec'')]"

text \<open>An axiom of the importer.\<close>
definition adecl_of :: "cenv \<Rightarrow> decl list \<Rightarrow> name \<Rightarrow> adecl" where
  "adecl_of C ds c = (c, (case c_const C c of Some (ps, _) \<Rightarrow> ps | None \<Rightarrow> []),
     the_tm (case map_of ds c of Some (ty, _) \<Rightarrow> ty | None \<Rightarrow> Sort level.Zero))"

end

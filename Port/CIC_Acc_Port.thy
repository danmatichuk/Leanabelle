theory CIC_Acc_Port
  imports CIC_Axioms CIC_Model.CIC_Acc
begin

text \<open>
  \<open>Acc\<close> in the chain. Lean's declarations of \<open>Acc\<close>, \<open>Acc.intro\<close> and \<open>Acc.rec\<close>, and the
  equation by which the recursor computes, are read from \<open>export/acc.sexp\<close>
  (\<open>lean/AccDump.lean\<close>). Their interpretations are the types of \<open>CIC_Acc\<close>; so an environment
  with a valid model can be extended by them, with the values of \<open>CIC_Acc\<close> (\<open>inv_acc\<close>). The
  equation is an axiom here, which holds in the model; the loader records it as a rule
  (\<open>s_rule\<close>), and that is how \<open>Acc.rec\<close> computes.
\<close>

local_setup \<open>fn lthy =>
  let
    val master = Resources.master_directory (Proof_Context.theory_of lthy);
    val consts = Lean_Exec.read_consts (Path.append master (Path.explode "../export/acc.sexp"));
    fun ty c =
      (case find_first (fn ({name, ...}: Lean_Exec.const) => name = c) consts of
        SOME {ty, ...} => ty
      | NONE => error ("Not in export/acc.sexp: " ^ c));
    fun def (b, c) lthy =
      Local_Theory.define ((b, NoSyn), ((Thm.def_binding b, @{attributes [code]}), ty c)) lthy |> snd;
  in
    fold def
      [(\<^binding>\<open>acc_ty\<close>, "Acc"), (\<^binding>\<open>accintro_ty\<close>, "Acc.intro"),
       (\<^binding>\<open>accrec_ty\<close>, "Acc.rec"), (\<^binding>\<open>acciota_ty\<close>, "ImplAux.Iota.Acc.intro")] lthy
  end
\<close>

thm acc_ty_def accintro_ty_def accrec_ty_def acciota_ty_def

section \<open>The interpretations of the declared types\<close>

definition acc_vals :: "model \<Rightarrow> bool" where
  "acc_vals M \<equiv> (\<forall>n. m_const M (Name STR ''Acc'') [n] = accV n) \<and>
     (\<forall>n. m_const M (Name STR ''Acc.intro'') [n] = 0) \<and>
     (\<forall>m n. m_const M (Name STR ''Acc.rec'') [m, n] = accrecV m n)"

lemma interp_acc_ty: "interp M \<sigma> acc_ty \<rho> [] = accT (\<sigma> (Name STR ''u''))"
  by (simp add: acc_ty_def accT_def relT_def sortV_zero)

lemma interp_accintro_ty:
  assumes "\<And>n. m_const M (Name STR ''Acc'') [n] = accV n"
  shows "interp M \<sigma> accintro_ty \<rho> [] = accintroT (\<sigma> (Name STR ''u''))"
  by (simp add: accintro_ty_def accintroT_def predsT_def relT_def sortV_zero assms)

lemma interp_accrec_ty:
  assumes "\<And>n. m_const M (Name STR ''Acc'') [n] = accV n"
    "\<And>n. m_const M (Name STR ''Acc.intro'') [n] = 0"
  shows "interp M \<sigma> accrec_ty \<rho> [] = accrecT (\<sigma> (Name STR ''u_1'')) (\<sigma> (Name STR ''u''))"
  by (simp add: accrec_ty_def accrecT_def accmoT_def accminT_def predsT_def relT_def sortV_zero assms)

text \<open>What the equation says, in the model.\<close>
definition acciotaT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "acciotaT u v = aPi (sortV v) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi (accmoT u v A R) (\<lambda>mo.
     aPi (accminT v A R mo) (\<lambda>i. aPi A (\<lambda>x. aPi (predsT v A R x) (\<lambda>h.
       aapp (aapp (aapp (eqV u) (aapp (aapp mo x) 0))
         (aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) x) 0))
         (aapp (aapp (aapp i x) h) (alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>a.
            aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) y)
              (aapp (aapp h y) a)))))))))))"

lemma interp_acciota_ty:
  assumes "acc_vals M" "base_vals M"
  shows "interp M \<sigma> acciota_ty \<rho> [] = acciotaT (\<sigma> (Name STR ''u_1'')) (\<sigma> (Name STR ''u''))"
  using assms
  by (simp add: acciota_ty_def acciotaT_def accmoT_def accminT_def predsT_def relT_def sortV_zero
      acc_vals_def base_vals_def)

lemma acciota_holds: "acciotaT u v = 1"
  unfolding acciotaT_def
proof (intro aPi_one)
  fix A R mo i x h
  assume A: "A \<in> elts (sortV v)" and R: "R \<in> elts (relT A)" and mo: "mo \<in> elts (accmoT u v A R)"
    and i: "i \<in> elts (accminT v A R mo)" and x: "x \<in> elts A" and h: "h \<in> elts (predsT v A R x)"
  from h have "\<And>y. below A R y x \<Longrightarrow> accP A R y"
    by (auto simp: predsT_eq[OF A R x] split: if_splits)
  with x have acc: "accP A R x" by (rule accP_intro)
  with A R x have t0: "0 \<in> elts (aapp (aapp (aapp (accV v) A) R) x)" by (simp add: accV_app)
  have ty: "aapp (aapp mo x) 0 \<in> elts (sortV u)"
    using aPi_D[OF aPi_D[OF mo[unfolded accmoT_def] x] t0] .
  have lhs: "aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) x) 0 = accF A R i x"
    by (rule accrecV_app[OF A R mo i x t0])
  have mem: "accF A R i x \<in> elts (aapp (aapp mo x) 0)" by (rule accF_mem[OF A R i acc])
  from accrec_iota[OF A R mo i x h] lhs mem eqV_app[OF ty mem mem]
  show "aapp (aapp (aapp (eqV u) (aapp (aapp mo x) 0))
         (aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) x) 0))
         (aapp (aapp (aapp i x) h) (alam A (\<lambda>y. alam (aapp (aapp R y) x) (\<lambda>a.
            aapp (aapp (aapp (aapp (aapp (aapp (accrecV u v) A) R) mo) i) y)
              (aapp (aapp h y) a))))) = 1"
    by simp
qed

section \<open>Extending an environment and its model\<close>

abbreviation "accN \<equiv> Name STR ''Acc''"
abbreviation "accintroN \<equiv> Name STR ''Acc.intro''"
abbreviation "accrecN \<equiv> Name STR ''Acc.rec''"
abbreviation "acciotaN \<equiv> Name STR ''ImplAux.Iota.Acc.intro''"
abbreviation "accps1 \<equiv> [Name STR ''u'']"
abbreviation "accps2 \<equiv> [Name STR ''u_1'', Name STR ''u'']"

definition ext_acc :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> senv" where
  "ext_acc C tA tI tR tE =
     ext_ax (ext_ax (ext_ax (ext_ax C (accN, accps1, tA)) (accintroN, accps1, tI))
       (accrecN, accps2, tR)) (acciotaN, accps2, tE)"

definition add_acc :: "model \<Rightarrow> model" where
  "add_acc M =
     add_val (add_val (add_val (add_val M accN (\<lambda>ns. accV (hd ns))) accintroN (\<lambda>_. 0))
       accrecN (\<lambda>ns. accrecV (hd ns) (hd (tl ns)))) acciotaN (\<lambda>_. 0)"

text \<open>What is checked: the types are the ones of \<open>export/acc.sexp\<close>, and the names are new.\<close>
definition acc_ok :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "acc_ok C tA tI tR tE \<equiv>
     Rep_tm tA = acc_ty \<and> Rep_tm tI = accintro_ty \<and> Rep_tm tR = accrec_ty \<and> Rep_tm tE = acciota_ty \<and>
     ok_ax C (accN, accps1, tA) \<and>
     ok_ax (ext_ax C (accN, accps1, tA)) (accintroN, accps1, tI) \<and>
     ok_ax (ext_ax (ext_ax C (accN, accps1, tA)) (accintroN, accps1, tI)) (accrecN, accps2, tR) \<and>
     ok_ax (ext_ax (ext_ax (ext_ax C (accN, accps1, tA)) (accintroN, accps1, tI)) (accrecN, accps2, tR))
       (acciotaN, accps2, tE)"

theorem inv_acc:
  assumes inv: "inv M C" and ok: "acc_ok C tA tI tR tE"
  shows "inv (add_acc M) (ext_acc C tA tI tR tE)"
proof -
  let ?M1 = "add_val M accN (\<lambda>ns. accV (hd ns))" and ?C1 = "ext_ax C (accN, accps1, tA)"
  let ?M2 = "add_val ?M1 accintroN (\<lambda>_. 0)" and ?C2 = "ext_ax ?C1 (accintroN, accps1, tI)"
  let ?M3 = "add_val ?M2 accrecN (\<lambda>ns. accrecV (hd ns) (hd (tl ns)))"
  let ?C3 = "ext_ax ?C2 (accrecN, accps2, tR)"
  from ok have tA: "Rep_tm tA = acc_ty" and tI: "Rep_tm tI = accintro_ty" and tR: "Rep_tm tR = accrec_ty"
    and tE: "Rep_tm tE = acciota_ty"
    and ok1: "ok_ax C (accN, accps1, tA)" and ok2: "ok_ax ?C1 (accintroN, accps1, tI)"
    and ok3: "ok_ax ?C2 (accrecN, accps2, tR)" and ok4: "ok_ax ?C3 (acciotaN, accps2, tE)"
    by (simp_all add: acc_ok_def)
  have one: "\<exists>l. us = [l]" if "length us = Suc 0" for us :: "level list"
    using that by (cases us) auto
  have two: "\<exists>l m. us = [l, m]" if "length us = Suc (Suc 0)" for us :: "level list"
    using that by (cases us; cases "tl us") auto
  have inv1: "inv ?M1 ?C1"
  proof (rule inv_val[OF inv ok1])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length accps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "accV (hd (map (evalL \<sigma>) us)) \<in>
        elts (sem M (\<lambda>p. evalL \<sigma> (inst_params accps1 us p)) \<rho> tA)"
      by (simp add: sem_rep tA interp_acc_ty accV_mem)
  qed
  have a1: "m_const ?M1 accN [n] = accV n" for n by (simp add: add_val_def)
  have inv2: "inv ?M2 ?C2"
  proof (rule inv_val[OF inv1 ok2])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length accps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "0 \<in> elts (sem ?M1 (\<lambda>p. evalL \<sigma> (inst_params accps1 us p)) \<rho> tI)"
      by (simp add: sem_rep tI interp_accintro_ty[OF a1] accintro_holds)
  qed
  have a2: "m_const ?M2 accN [n] = accV n" "m_const ?M2 accintroN [n] = 0" for n
    by (simp_all add: add_val_def)
  have inv3: "inv ?M3 ?C3"
  proof (rule inv_val[OF inv2 ok3])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length accps2"
    then obtain l m where "us = [l, m]" using two[of us] by auto
    then show "accrecV (hd (map (evalL \<sigma>) us)) (hd (tl (map (evalL \<sigma>) us))) \<in>
        elts (sem ?M2 (\<lambda>p. evalL \<sigma> (inst_params accps2 us p)) \<rho> tR)"
      by (simp add: sem_rep tR interp_accrec_ty[OF a2] accrecV_mem inst_params_def)
  qed
  have a3: "acc_vals ?M3" by (simp add: acc_vals_def add_val_def)
  have b3: "base_vals ?M3" using inv3 by (simp add: inv_def)
  have "inv (add_val ?M3 acciotaN (\<lambda>_. 0)) (ext_ax ?C3 (acciotaN, accps2, tE))"
  proof (rule inv_val[OF inv3 ok4])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length accps2"
    then obtain l m where "us = [l, m]" using two[of us] by auto
    then show "0 \<in> elts (sem ?M3 (\<lambda>p. evalL \<sigma> (inst_params accps2 us p)) \<rho> tE)"
      by (simp add: sem_rep tE interp_acciota_ty[OF a3 b3] acciota_holds inst_params_def)
  qed
  then show ?thesis by (simp add: add_acc_def ext_acc_def)
qed

end

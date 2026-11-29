theory CIC_Quot_Port
  imports CIC_Axioms CIC_Model.CIC_Quot
begin

text \<open>
  Quotients in the chain. Lean's declarations of \<open>Quot\<close>, \<open>Quot.mk\<close>, \<open>Quot.lift\<close> and
  \<open>Quot.ind\<close>, the axiom \<open>Quot.sound\<close>, and the equation by which \<open>Quot.lift\<close> computes, are read
  from \<open>export/quot.sexp\<close> (\<open>lean/QuotDump.lean\<close>). Their interpretations are the types of
  \<open>CIC_Quot\<close>; so an environment with a valid model can be extended by them, with the values of
  \<open>CIC_Quot\<close> (\<open>inv_quot\<close>). \<open>Quot.ind\<close>, \<open>Quot.sound\<close> and the equation are propositions that
  hold in the model. The equation can be recorded as a rule (\<open>s_rule\<close>, \<open>inv_quot_rule\<close>), and
  that is how \<open>Quot.lift\<close> computes.
\<close>

local_setup \<open>fn lthy =>
  let
    val master = Resources.master_directory (Proof_Context.theory_of lthy);
    val consts = Lean_Exec.read_consts (Path.append master (Path.explode "../export/quot.sexp"));
    fun ty c =
      (case find_first (fn ({name, ...}: Lean_Exec.const) => name = c) consts of
        SOME {ty, ...} => ty
      | NONE => error ("Not in export/quot.sexp: " ^ c));
    fun def (b, c) lthy =
      Local_Theory.define ((b, NoSyn), ((Thm.def_binding b, @{attributes [code]}), ty c)) lthy |> snd;
  in
    fold def
      [(\<^binding>\<open>quot_ty\<close>, "Quot"), (\<^binding>\<open>quotmk_ty\<close>, "Quot.mk"),
       (\<^binding>\<open>quotlift_ty\<close>, "Quot.lift"), (\<^binding>\<open>quotind_ty\<close>, "Quot.ind"),
       (\<^binding>\<open>quotsound_ty\<close>, "Quot.sound"), (\<^binding>\<open>quotiota_ty\<close>, "ImplAux.Iota.Quot.mk")] lthy
  end
\<close>

thm quot_ty_def quotmk_ty_def quotlift_ty_def quotind_ty_def quotsound_ty_def quotiota_ty_def

section \<open>The interpretations of the declared types\<close>

definition quot_vals :: "model \<Rightarrow> bool" where
  "quot_vals M \<equiv> (\<forall>n. m_const M (Name STR ''Quot'') [n] = quotV n) \<and>
     (\<forall>n. m_const M (Name STR ''Quot.mk'') [n] = quotmkV n) \<and>
     (\<forall>m n. m_const M (Name STR ''Quot.lift'') [m, n] = quotliftV m n)"

lemma interp_quot_ty: "interp M \<sigma> quot_ty \<rho> [] = quotT (\<sigma> (Name STR ''u''))"
  by (simp add: quot_ty_def quotT_def relT_def sortV_zero)

lemma interp_quotmk_ty:
  assumes "\<And>n. m_const M (Name STR ''Quot'') [n] = quotV n"
  shows "interp M \<sigma> quotmk_ty \<rho> [] = quotmkT (\<sigma> (Name STR ''u''))"
  by (simp add: quotmk_ty_def quotmkT_def relT_def sortV_zero assms)

lemma interp_quotlift_ty:
  assumes "\<And>n. m_const M (Name STR ''Quot'') [n] = quotV n" "base_vals M"
  shows "interp M \<sigma> quotlift_ty \<rho> [] = quotliftT (\<sigma> (Name STR ''u'')) (\<sigma> (Name STR ''v''))"
  using assms
  by (simp add: quotlift_ty_def quotliftT_def respT_def relT_def sortV_zero base_vals_def)

lemma interp_quotind_ty:
  assumes "\<And>n. m_const M (Name STR ''Quot'') [n] = quotV n"
    "\<And>n. m_const M (Name STR ''Quot.mk'') [n] = quotmkV n"
  shows "interp M \<sigma> quotind_ty \<rho> [] = quotindT (\<sigma> (Name STR ''u''))"
  by (simp add: quotind_ty_def quotindT_def relT_def sortV_zero assms)

lemma interp_quotsound_ty:
  assumes "\<And>n. m_const M (Name STR ''Quot'') [n] = quotV n"
    "\<And>n. m_const M (Name STR ''Quot.mk'') [n] = quotmkV n" "base_vals M"
  shows "interp M \<sigma> quotsound_ty \<rho> [] = quotsoundT (\<sigma> (Name STR ''u''))"
  using assms
  by (simp add: quotsound_ty_def quotsoundT_def relT_def sortV_zero base_vals_def)

text \<open>What the equation says, in the model.\<close>
definition quotiotaT :: "nat \<Rightarrow> nat \<Rightarrow> V" where
  "quotiotaT u v = aPi (sortV u) (\<lambda>A. aPi (relT A) (\<lambda>R. aPi (sortV v) (\<lambda>B.
     aPi (aPi A (\<lambda>_. B)) (\<lambda>f. aPi (respT v A R B f) (\<lambda>h. aPi A (\<lambda>a.
       aapp (aapp (aapp (eqV v) B)
         (aapp (aapp (aapp (aapp (aapp (aapp (quotliftV u v) A) R) B) f) h)
            (aapp (aapp (aapp (quotmkV u) A) R) a)))
         (aapp f a)))))))"

lemma interp_quotiota_ty:
  assumes "quot_vals M" "base_vals M"
  shows "interp M \<sigma> quotiota_ty \<rho> [] = quotiotaT (\<sigma> (Name STR ''u'')) (\<sigma> (Name STR ''v''))"
  using assms
  by (simp add: quotiota_ty_def quotiotaT_def respT_def relT_def sortV_zero
      quot_vals_def base_vals_def)

lemma quotiota_holds: "quotiotaT u v = 1"
  unfolding quotiotaT_def
proof (intro aPi_one)
  fix A R B f h a
  assume A: "A \<in> elts (sortV u)" and R: "R \<in> elts (relT A)" and B: "B \<in> elts (sortV v)"
    and f: "f \<in> elts (aPi A (\<lambda>_. B))" and h: "h \<in> elts (respT v A R B f)" and a: "a \<in> elts A"
  have mem: "aapp f a \<in> elts B" by (rule aPi_D[OF f a])
  from quotlift_iota[OF A R B f h a] eqV_app[OF B mem mem]
  show "aapp (aapp (aapp (eqV v) B)
         (aapp (aapp (aapp (aapp (aapp (aapp (quotliftV u v) A) R) B) f) h)
            (aapp (aapp (aapp (quotmkV u) A) R) a)))
         (aapp f a) = 1"
    by simp
qed

section \<open>Extending an environment and its model\<close>

abbreviation "quotN \<equiv> Name STR ''Quot''"
abbreviation "quotmkN \<equiv> Name STR ''Quot.mk''"
abbreviation "quotliftN \<equiv> Name STR ''Quot.lift''"
abbreviation "quotindN \<equiv> Name STR ''Quot.ind''"
abbreviation "quotsoundN \<equiv> Name STR ''Quot.sound''"
abbreviation "quotiotaN \<equiv> Name STR ''ImplAux.Iota.Quot.mk''"
abbreviation "quotps1 \<equiv> [Name STR ''u'']"
abbreviation "quotps2 \<equiv> [Name STR ''u'', Name STR ''v'']"

text \<open>The types of \<open>Quot\<close>, \<open>Quot.mk\<close>, \<open>Quot.lift\<close>, \<open>Quot.ind\<close>, \<open>Quot.sound\<close> and the equation.\<close>
definition ext_quot :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> senv" where
  "ext_quot C tQ tM tL tI tS tE =
     ext_ax (ext_ax (ext_ax (ext_ax (ext_ax (ext_ax C (quotN, quotps1, tQ)) (quotmkN, quotps1, tM))
       (quotliftN, quotps2, tL)) (quotindN, quotps1, tI)) (quotsoundN, quotps1, tS))
       (quotiotaN, quotps2, tE)"

definition add_quot :: "model \<Rightarrow> model" where
  "add_quot M =
     add_val (add_val (add_val (add_val (add_val (add_val M quotN (\<lambda>ns. quotV (hd ns)))
       quotmkN (\<lambda>ns. quotmkV (hd ns))) quotliftN (\<lambda>ns. quotliftV (hd ns) (hd (tl ns))))
       quotindN (\<lambda>_. 0)) quotsoundN (\<lambda>_. 0)) quotiotaN (\<lambda>_. 0)"

text \<open>What is checked: the types are the ones of \<open>export/quot.sexp\<close>, and the names are new.\<close>
definition quot_ok :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "quot_ok C tQ tM tL tI tS tE \<equiv>
     Rep_tm tQ = quot_ty \<and> Rep_tm tM = quotmk_ty \<and> Rep_tm tL = quotlift_ty \<and>
     Rep_tm tI = quotind_ty \<and> Rep_tm tS = quotsound_ty \<and> Rep_tm tE = quotiota_ty \<and>
     (let C1 = ext_ax C (quotN, quotps1, tQ);
          C2 = ext_ax C1 (quotmkN, quotps1, tM);
          C3 = ext_ax C2 (quotliftN, quotps2, tL);
          C4 = ext_ax C3 (quotindN, quotps1, tI);
          C5 = ext_ax C4 (quotsoundN, quotps1, tS)
      in ok_ax C (quotN, quotps1, tQ) \<and> ok_ax C1 (quotmkN, quotps1, tM) \<and>
         ok_ax C2 (quotliftN, quotps2, tL) \<and> ok_ax C3 (quotindN, quotps1, tI) \<and>
         ok_ax C4 (quotsoundN, quotps1, tS) \<and> ok_ax C5 (quotiotaN, quotps2, tE))"

theorem inv_quot:
  assumes inv: "inv M C" and ok: "quot_ok C tQ tM tL tI tS tE"
  shows "inv (add_quot M) (ext_quot C tQ tM tL tI tS tE)"
proof -
  let ?M1 = "add_val M quotN (\<lambda>ns. quotV (hd ns))" and ?C1 = "ext_ax C (quotN, quotps1, tQ)"
  let ?M2 = "add_val ?M1 quotmkN (\<lambda>ns. quotmkV (hd ns))"
  let ?C2 = "ext_ax ?C1 (quotmkN, quotps1, tM)"
  let ?M3 = "add_val ?M2 quotliftN (\<lambda>ns. quotliftV (hd ns) (hd (tl ns)))"
  let ?C3 = "ext_ax ?C2 (quotliftN, quotps2, tL)"
  let ?M4 = "add_val ?M3 quotindN (\<lambda>_. 0)" and ?C4 = "ext_ax ?C3 (quotindN, quotps1, tI)"
  let ?M5 = "add_val ?M4 quotsoundN (\<lambda>_. 0)" and ?C5 = "ext_ax ?C4 (quotsoundN, quotps1, tS)"
  from ok have tQ: "Rep_tm tQ = quot_ty" and tM: "Rep_tm tM = quotmk_ty"
    and tL: "Rep_tm tL = quotlift_ty" and tI: "Rep_tm tI = quotind_ty"
    and tS: "Rep_tm tS = quotsound_ty" and tE: "Rep_tm tE = quotiota_ty"
    and ok1: "ok_ax C (quotN, quotps1, tQ)" and ok2: "ok_ax ?C1 (quotmkN, quotps1, tM)"
    and ok3: "ok_ax ?C2 (quotliftN, quotps2, tL)" and ok4: "ok_ax ?C3 (quotindN, quotps1, tI)"
    and ok5: "ok_ax ?C4 (quotsoundN, quotps1, tS)" and ok6: "ok_ax ?C5 (quotiotaN, quotps2, tE)"
    by (simp_all add: quot_ok_def Let_def)
  have one: "\<exists>l. us = [l]" if "length us = Suc 0" for us :: "level list"
    using that by (cases us) auto
  have two: "\<exists>l m. us = [l, m]" if "length us = Suc (Suc 0)" for us :: "level list"
    using that by (cases us; cases "tl us") auto
  have inv1: "inv ?M1 ?C1"
  proof (rule inv_val[OF inv ok1])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length quotps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "quotV (hd (map (evalL \<sigma>) us)) \<in>
        elts (sem M (\<lambda>p. evalL \<sigma> (inst_params quotps1 us p)) \<rho> tQ)"
      by (simp add: sem_rep tQ interp_quot_ty quotV_mem)
  qed
  have a1: "m_const ?M1 quotN [n] = quotV n" for n by (simp add: add_val_def)
  have inv2: "inv ?M2 ?C2"
  proof (rule inv_val[OF inv1 ok2])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length quotps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "quotmkV (hd (map (evalL \<sigma>) us)) \<in>
        elts (sem ?M1 (\<lambda>p. evalL \<sigma> (inst_params quotps1 us p)) \<rho> tM)"
      by (simp add: sem_rep tM interp_quotmk_ty[OF a1] quotmkV_mem)
  qed
  have a2: "m_const ?M2 quotN [n] = quotV n" "m_const ?M2 quotmkN [n] = quotmkV n" for n
    by (simp_all add: add_val_def)
  have b2: "base_vals ?M2" using inv2 by (simp add: inv_def)
  have inv3: "inv ?M3 ?C3"
  proof (rule inv_val[OF inv2 ok3])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length quotps2"
    then obtain l m where "us = [l, m]" using two[of us] by auto
    then show "quotliftV (hd (map (evalL \<sigma>) us)) (hd (tl (map (evalL \<sigma>) us))) \<in>
        elts (sem ?M2 (\<lambda>p. evalL \<sigma> (inst_params quotps2 us p)) \<rho> tL)"
      by (simp add: sem_rep tL interp_quotlift_ty[OF a2(1) b2] quotliftV_mem inst_params_def)
  qed
  have a3: "m_const ?M3 quotN [n] = quotV n" "m_const ?M3 quotmkN [n] = quotmkV n" for n
    by (simp_all add: add_val_def)
  have inv4: "inv ?M4 ?C4"
  proof (rule inv_val[OF inv3 ok4])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length quotps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "0 \<in> elts (sem ?M3 (\<lambda>p. evalL \<sigma> (inst_params quotps1 us p)) \<rho> tI)"
      by (simp add: sem_rep tI interp_quotind_ty[OF a3] quotind_holds)
  qed
  have a4: "m_const ?M4 quotN [n] = quotV n" "m_const ?M4 quotmkN [n] = quotmkV n" for n
    by (simp_all add: add_val_def)
  have b4: "base_vals ?M4" using inv4 by (simp add: inv_def)
  have inv5: "inv ?M5 ?C5"
  proof (rule inv_val[OF inv4 ok5])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length quotps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "0 \<in> elts (sem ?M4 (\<lambda>p. evalL \<sigma> (inst_params quotps1 us p)) \<rho> tS)"
      by (simp add: sem_rep tS interp_quotsound_ty[OF a4 b4] quotsound_holds)
  qed
  have a5: "quot_vals ?M5" by (simp add: quot_vals_def add_val_def)
  have b5: "base_vals ?M5" using inv5 by (simp add: inv_def)
  have "inv (add_val ?M5 quotiotaN (\<lambda>_. 0)) (ext_ax ?C5 (quotiotaN, quotps2, tE))"
  proof (rule inv_val[OF inv5 ok6])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length quotps2"
    then obtain l m where "us = [l, m]" using two[of us] by auto
    then show "0 \<in> elts (sem ?M5 (\<lambda>p. evalL \<sigma> (inst_params quotps2 us p)) \<rho> tE)"
      by (simp add: sem_rep tE interp_quotiota_ty[OF a5 b5] quotiota_holds inst_params_def)
  qed
  then show ?thesis by (simp add: add_quot_def ext_quot_def)
qed

text \<open>
  With the equation as a rule: \<open>Quot.lift\<close> looks at its sixth argument, and \<open>Quot.mk\<close> has two
  parameters.
\<close>
theorem inv_quot_rule:
  assumes "inv M C" "quot_ok C tQ tM tL tI tS tE"
  shows "inv (add_quot M)
    (ext_rule (ext_quot C tQ tM tL tI tS tE) quotliftN 5 quotmkN 2 quotiotaN)"
  by (rule inv_rule[OF inv_quot[OF assms]])

end

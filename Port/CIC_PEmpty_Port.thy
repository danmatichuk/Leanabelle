theory CIC_PEmpty_Port
  imports CIC_Axioms CIC_Model.CIC_PEmpty
begin

text \<open>
  \<open>PEmpty\<close> in the chain. Lean's declarations of \<open>PEmpty\<close> and \<open>PEmpty.rec\<close> are read from
  \<open>export/pempty.sexp\<close> (\<open>lean/PEmptyDump.lean\<close>). Their interpretations are the types of
  \<open>CIC_PEmpty\<close>; so an environment with a valid model can be extended by them, with the values of
  \<open>CIC_PEmpty\<close> (\<open>inv_pempty\<close>). The recursor has no equation: there is no constructor.
\<close>

local_setup \<open>fn lthy =>
  let
    val master = Resources.master_directory (Proof_Context.theory_of lthy);
    val consts = Lean_Exec.read_consts (Path.append master (Path.explode "../export/pempty.sexp"));
    fun ty c =
      (case find_first (fn ({name, ...}: Lean_Exec.const) => name = c) consts of
        SOME {ty, ...} => ty
      | NONE => error ("Not in export/pempty.sexp: " ^ c));
    fun def (b, c) lthy =
      Local_Theory.define ((b, NoSyn), ((Thm.def_binding b, @{attributes [code]}), ty c)) lthy |> snd;
  in
    fold def [(\<^binding>\<open>pempty_ty\<close>, "PEmpty"), (\<^binding>\<open>pemptyrec_ty\<close>, "PEmpty.rec")] lthy
  end
\<close>

thm pempty_ty_def pemptyrec_ty_def

section \<open>The interpretations of the declared types\<close>

lemma interp_pempty_ty: "interp M \<sigma> pempty_ty \<rho> [] = sortV (\<sigma> (Name STR ''u''))"
  by (simp add: pempty_ty_def)

lemma interp_pemptyrec_ty:
  assumes "\<And>n. m_const M (Name STR ''PEmpty'') [n] = 0"
  shows "interp M \<sigma> pemptyrec_ty \<rho> [] = pemptyrecT (\<sigma> (Name STR ''u_1''))"
  by (simp add: pemptyrec_ty_def pemptyrecT_def pemptymoT_def assms)

section \<open>Extending an environment and its model\<close>

abbreviation "pemptyN \<equiv> Name STR ''PEmpty''"
abbreviation "pemptyrecN \<equiv> Name STR ''PEmpty.rec''"
abbreviation "pemptyps1 \<equiv> [Name STR ''u'']"
abbreviation "pemptyps2 \<equiv> [Name STR ''u_1'', Name STR ''u'']"

definition ext_pempty :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> senv" where
  "ext_pempty C tP tR = ext_ax (ext_ax C (pemptyN, pemptyps1, tP)) (pemptyrecN, pemptyps2, tR)"

definition add_pempty :: "model \<Rightarrow> model" where
  "add_pempty M = add_val (add_val M pemptyN (\<lambda>_. 0)) pemptyrecN (\<lambda>ns. pemptyrecV (hd ns))"

text \<open>What is checked: the types are the ones of \<open>export/pempty.sexp\<close>, and the names are new.\<close>
definition pempty_ok :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "pempty_ok C tP tR \<equiv>
     Rep_tm tP = pempty_ty \<and> Rep_tm tR = pemptyrec_ty \<and>
     ok_ax C (pemptyN, pemptyps1, tP) \<and>
     ok_ax (ext_ax C (pemptyN, pemptyps1, tP)) (pemptyrecN, pemptyps2, tR)"

theorem inv_pempty:
  assumes inv: "inv M C" and ok: "pempty_ok C tP tR"
  shows "inv (add_pempty M) (ext_pempty C tP tR)"
proof -
  let ?M1 = "add_val M pemptyN (\<lambda>_. 0)" and ?C1 = "ext_ax C (pemptyN, pemptyps1, tP)"
  from ok have tP: "Rep_tm tP = pempty_ty" and tR: "Rep_tm tR = pemptyrec_ty"
    and ok1: "ok_ax C (pemptyN, pemptyps1, tP)" and ok2: "ok_ax ?C1 (pemptyrecN, pemptyps2, tR)"
    by (simp_all add: pempty_ok_def)
  have one: "\<exists>l. us = [l]" if "length us = Suc 0" for us :: "level list"
    using that by (cases us) auto
  have two: "\<exists>l m. us = [l, m]" if "length us = Suc (Suc 0)" for us :: "level list"
    using that by (cases us; cases "tl us") auto
  have inv1: "inv ?M1 ?C1"
  proof (rule inv_val[OF inv ok1])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length pemptyps1"
    then obtain l where "us = [l]" using one[of us] by auto
    then show "0 \<in> elts (sem M (\<lambda>p. evalL \<sigma> (inst_params pemptyps1 us p)) \<rho> tP)"
      by (simp add: sem_rep tP interp_pempty_ty empty_sortV)
  qed
  have a1: "m_const ?M1 pemptyN [n] = 0" for n by (simp add: add_val_def)
  have "inv (add_val ?M1 pemptyrecN (\<lambda>ns. pemptyrecV (hd ns))) (ext_ax ?C1 (pemptyrecN, pemptyps2, tR))"
  proof (rule inv_val[OF inv1 ok2])
    fix us :: "level list" and \<sigma> \<rho>
    assume "length us = length pemptyps2"
    then obtain l m where "us = [l, m]" using two[of us] by auto
    then show "pemptyrecV (hd (map (evalL \<sigma>) us)) \<in>
        elts (sem ?M1 (\<lambda>p. evalL \<sigma> (inst_params pemptyps2 us p)) \<rho> tR)"
      by (simp add: sem_rep tR interp_pemptyrec_ty[OF a1] pemptyrecV_mem inst_params_def)
  qed
  then show ?thesis by (simp add: add_pempty_def ext_pempty_def)
qed

end

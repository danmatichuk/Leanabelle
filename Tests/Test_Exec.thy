theory Test_Exec
  imports CIC_Base.CIC_Incr
begin

text \<open>
  \<open>export/basic.sexp\<close>: \<open>id\<close>, \<open>Nat.add\<close>, \<open>Nat.add_zero\<close> and what they depend on (39
  declarations), dumped from Lean 4.35.0 with \<open>lean/Dump.lean\<close>.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Basic\<close> (Path.explode "../export/basic.sexp")\<close>

ML \<open>Lean_Exec.compile \<^context> "Basic"\<close>

text \<open>Every evaluation is limited to a few seconds.\<close>

ML \<open>
  val failed = Lean_Exec.check \<^context> {seconds = 5, verbose = false} "Basic";
  val _ = \<^assert> (null failed);
\<close>

text \<open>The checker does reject: a wrong type, a term that is not a type, a wrong statement.\<close>

ML \<open>
  fun eval_bool ctxt t =
    Timeout.apply (Time.fromSeconds 20) (fn () => Code_Evaluation.dynamic_value_strict ctxt t) ();
  fun rejects ctxt t =
    let val res = eval_bool ctxt t in
      writeln (Syntax.string_of_term ctxt t ^ " = " ^ Syntax.string_of_term ctxt res);
      \<^assert> (res aconv \<^term>\<open>False\<close>)
    end;
\<close>

ML \<open>
  val _ = rejects \<^context> \<^term>\<open>check_value_lim Basic Basic_val0 Basic_ty1\<close>;
  val _ = rejects \<^context> \<^term>\<open>check_type_lim Basic (Const (Name STR ''Nat.zero'') [])\<close>;
  val _ = rejects \<^context> \<^term>\<open>check_value_lim Basic Basic_val38
    (App (App (App (Const (Name STR ''Eq'') [level.Succ level.Zero]) (Const (Name STR ''Nat'') []))
       (Lit (literal.Nat 1))) (Lit (literal.Nat 2)))\<close>;
\<close>

section \<open>The resulting theorems\<close>

text \<open>
  One evaluation of the generated code establishes that no declaration fails. With the
  soundness theorem this gives a typing derivation for each of them, under the assumed
  metatheory for this environment.
\<close>

lemma Basic_checked: "failed_decls Basic Basic_decls = []"
  by eval

lemmas Basic_types = failed_decls_sound(1)[OF _ Basic_checked]
lemmas Basic_values = failed_decls_sound(2)[OF _ Basic_checked]

text \<open>For example \<open>Nat.add_zero\<close>, the last declaration: its proof term has its statement as type.\<close>

theorem Nat_add_zero_typed:
  assumes "well_behaved (env_of Basic)"
  shows "env_of Basic;Map.empty \<turnstile> Basic_val38 : Basic_ty38"
  by (rule Basic_values[OF assms, where nm = "(Name STR ''Nat.add_zero'')"]) (simp_all add: Basic_decls_def)

section \<open>Checking in order\<close>

text \<open>
  The same declarations, each checked against the declarations before it only. This is the
  statement that rules out circular dependencies.
\<close>

lemma Basic_in_order: "check_groups Basic {} Basic_groups"
  by eval

lemmas Basic_in_order_types = check_groups_sound(1)[OF _ Basic_in_order]
lemmas Basic_in_order_values = check_groups_sound(2)[OF _ Basic_in_order]

end

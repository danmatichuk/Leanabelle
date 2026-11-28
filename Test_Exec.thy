theory Test_Exec
  imports CIC_Verified
begin

text \<open>
  \<open>export/basic.sexp\<close>: \<open>id\<close>, \<open>Nat.add\<close>, \<open>Nat.add_zero\<close> and what they depend on (39
  declarations), dumped from Lean 4.35.0 with \<open>lean/Dump.lean\<close>.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Basic\<close> (Path.explode "export/basic.sexp")\<close>

ML \<open>Lean_Exec.compile \<^context> "Basic"\<close>

text \<open>Every evaluation is limited to a few seconds.\<close>

ML \<open>
  val (res, t) = Lean_Exec.check_decl {seconds = 5} "Basic" 50 0;
  val _ = writeln ("id: " ^ (case res of Lean_Exec.Ok => "ok" | Lean_Exec.Failed s => "FAILED " ^ s
    | Lean_Exec.Timeout => "TIMEOUT") ^ " " ^ Time.toString t);
\<close>

ML \<open>
  val failed = Lean_Exec.check \<^context> {seconds = 5, fuels = [50, 200, 1000]} "Basic";
\<close>

text \<open>The checker does reject: wrong types, non-types, and too little fuel.\<close>

ML \<open>
  fun eval_bool ctxt t =
    let
      val start = Timing.start ();
      val res = Timeout.apply (Time.fromSeconds 20)
        (fn () => Code_Evaluation.dynamic_value_strict ctxt t) ();
    in
      writeln (Syntax.string_of_term ctxt t ^ " = " ^ Syntax.string_of_term ctxt res ^ "  (" ^
        Time.toString (#elapsed (Timing.result start)) ^ "s)")
    end;
  val nat_add_zero = find_index (fn c => #name c = "Nat.add_zero") (#consts (Lean_Exec.get \<^context> "Basic"));
  val _ = writeln ("Nat.add_zero is declaration " ^ string_of_int nat_add_zero);
\<close>

ML \<open>
  val _ = eval_bool \<^context> \<^term>\<open>check_value Basic 50 Basic_val0 Basic_ty1\<close>;
  val _ = eval_bool \<^context> \<^term>\<open>check_type Basic 50 (Const ''Nat.zero'' [])\<close>;
  val _ = eval_bool \<^context> \<^term>\<open>check_value Basic 50 Basic_val38 Basic_ty38\<close>;
  val _ = eval_bool \<^context> \<^term>\<open>check_value Basic 50 Basic_val38 
    (App (App (App (Const ''Eq'' [level.Succ level.Zero]) (Const ''Nat'' [])) 
       (Lit (literal.Nat 1))) (Lit (literal.Nat 2)))\<close>;
  val _ = eval_bool \<^context> \<^term>\<open>map (\<lambda>n. check_value Basic n Basic_val38 Basic_ty38) [5, 10, 15, 20, 30]\<close>;
\<close>

text \<open>All declarations in one evaluation.\<close>

ML \<open>
  val _ = eval_bool \<^context> \<^term>\<open>failed_decls Basic Basic_decls 50\<close>;
  val _ = eval_bool \<^context> \<^term>\<open>failed_decls Basic Basic_decls 15\<close>;
\<close>

section \<open>The resulting theorems\<close>

text \<open>
  One evaluation of the generated code establishes that no declaration fails. With the
  soundness theorem this gives a typing derivation for each of them, under the assumed
  metatheory for this environment.
\<close>

lemma Basic_checked: "failed_decls Basic Basic_decls 50 = []"
  by eval

lemmas Basic_types = failed_decls_sound(1)[OF _ Basic_checked]
lemmas Basic_values = failed_decls_sound(2)[OF _ Basic_checked]

text \<open>For example \<open>Nat.add_zero\<close>, the last declaration: its proof term has its statement as type.\<close>

theorem Nat_add_zero_typed:
  assumes "well_behaved (env_of Basic)"
  shows "env_of Basic;Map.empty \<turnstile> Basic_val38 : Basic_ty38"
  by (rule Basic_values[OF assms, where nm = "''Nat.add_zero''"]) (simp_all add: Basic_decls_def)

end

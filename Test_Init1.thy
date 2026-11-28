theory Test_Init1
  imports CIC_Incr
begin

text \<open>
  \<open>export/init1.sexp\<close>: 185 declarations from Lean's \<open>Init\<close> (Lean 4.35.0): \<open>Nat.add_comm\<close>,
  \<open>Nat.add_assoc\<close>, \<open>Nat.mul_comm\<close>, \<open>Nat.le_refl\<close>, \<open>Nat.lt_irrefl\<close>, \<open>List.append_assoc\<close>,
  \<open>List.length_append\<close>, \<open>List.map_map\<close>, \<open>Eq.symm\<close>, \<open>Eq.trans\<close>, \<open>congrArg\<close>, \<open>Option.map\<close>,
  \<open>Prod.fst\<close> and what they depend on.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Init1\<close> (Path.explode "export/init1.sexp")\<close>

ML \<open>Lean_Exec.compile \<^context> "Init1"\<close>

text \<open>
  Every evaluation is limited to a few seconds. All declarations check except \<open>eq_of_heq\<close>,
  which needs the K-rule that the checker does not have yet.
\<close>

ML \<open>
  val failed = Lean_Exec.check \<^context> {seconds = 10, verbose = false} "Init1";
  val _ = \<^assert> (failed = ["eq_of_heq"]);
\<close>

end

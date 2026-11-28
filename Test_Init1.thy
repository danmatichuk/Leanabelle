theory Test_Init1
  imports CIC_Verified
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
  Every evaluation is limited to a few seconds. With this limit 179 of the 185 declarations
  check. \<open>Nat.succ_add._f\<close>, \<open>Nat.add_comm._f\<close> and \<open>List.append_assoc\<close> need 7 to 10 seconds;
  \<open>Nat.succ_mul\<close> and \<open>List.length_append\<close> do not finish within 60 seconds; \<open>eq_of_heq\<close> is
  rejected (the checker has no K-rule yet).
\<close>

ML \<open>
  val failed = Lean_Exec.check \<^context> {seconds = 5, fuels = [100]} "Init1";
\<close>

end

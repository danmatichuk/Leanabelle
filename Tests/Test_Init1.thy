theory Test_Init1
  imports CIC_Base.CIC_Incr
begin

text \<open>
  \<open>export/init1.sexp\<close>: 185 declarations from Lean's \<open>Init\<close> (Lean 4.35.0): \<open>Nat.add_comm\<close>,
  \<open>Nat.add_assoc\<close>, \<open>Nat.mul_comm\<close>, \<open>Nat.le_refl\<close>, \<open>Nat.lt_irrefl\<close>, \<open>List.append_assoc\<close>,
  \<open>List.length_append\<close>, \<open>List.map_map\<close>, \<open>Eq.symm\<close>, \<open>Eq.trans\<close>, \<open>congrArg\<close>, \<open>Option.map\<close>,
  \<open>Prod.fst\<close> and what they depend on.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Init1\<close> (Path.explode "../export/init1.sexp")\<close>

ML \<open>Lean_Exec.compile \<^context> "Init1"\<close>

text \<open>Every evaluation is limited to a few seconds. All declarations check.\<close>

ML \<open>
  val failed = Lean_Exec.check \<^context> {seconds = 10, verbose = false} "Init1";
  val _ = \<^assert> (null failed);
\<close>

text \<open>They also check in order, each against the declarations before it only.\<close>

ML \<open>
  val start = Timing.start ();
  val result =
    Timeout.apply (Time.fromSeconds 120) (fn () =>
      Code_Evaluation.dynamic_value_strict \<^context> \<^term>\<open>check_groups Init1 {} Init1_groups\<close>) ();
  val _ = writeln ("in order: " ^ Syntax.string_of_term \<^context> result ^ " (" ^
    Timing.message (Timing.result start) ^ ")");
  val _ = \<^assert> (result aconv \<^term>\<open>True\<close>);
\<close>

end

theory Test_Cases
  imports CIC_Base.CIC_Incr
begin

text \<open>
  \<open>export/tests.sexp\<close>, written by \<open>lean/Tests.lean\<close>: declarations named \<open>pos.*\<close> must be
  accepted and those named \<open>neg.*\<close> must be rejected. The positive cases (the K-rule, eta for
  structures and for functions, proof irrelevance, literals, projections) are theorems that
  Lean accepts. The negative cases are statements paired with a proof of something else, or raw
  ill-typed terms.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Cases\<close> (Path.explode "../export/tests.sexp")\<close>

ML \<open>Lean_Exec.compile \<^context> "Cases"\<close>

text \<open>
  A negative case must be rejected outright; running into the time limit does not count.
\<close>

ML \<open>
  val names = map #name (#consts (Lean_Exec.get \<^context> "Cases"));
  val results = map_index (fn (k, name) =>
    (name, #1 (Lean_Exec.check_decl {seconds = 10} "Cases" k))) names;
  fun show (name, res) =
    name ^ ": " ^ (case res of Lean_Exec.Ok => "accepted" | Lean_Exec.Failed part =>
      "rejected (" ^ part ^ ")" | Lean_Exec.Timeout => "TIMEOUT");
  val wrong = results |> filter (fn (name, res) =>
    (case res of
      Lean_Exec.Ok => String.isPrefix "neg." name
    | Lean_Exec.Failed _ => not (String.isPrefix "neg." name)
    | Lean_Exec.Timeout => true));
  val _ = List.app (writeln o show)
    (filter (fn (name, _) => String.isPrefix "neg." name orelse String.isPrefix "pos." name) results);
  val _ = null wrong orelse error ("Not as expected:\n" ^ cat_lines (map show wrong));
\<close>

section \<open>Checking in order\<close>

text \<open>
  A definition that refers to itself: accepted if it may see itself, rejected by the check in
  order.
\<close>

definition loop_env :: cenv where
  "loop_env \<equiv> Cases\<lparr>c_const := (c_const Cases)((Name STR ''loop'') \<mapsto> ([], Const (Name STR ''Nat'') []))\<rparr>"

definition loop_decl :: decl where
  "loop_decl \<equiv> ((Name STR ''loop''), Const (Name STR ''Nat'') [], Some (Const (Name STR ''loop'') []))"

definition without_neg :: "decl_group list \<Rightarrow> decl_group list" where
  "without_neg gs \<equiv> filter (\<lambda>(self, ds). \<not> (\<exists>d \<in> set ds. take 4 (String.explode (name_lit (fst d))) = ''neg.'')) gs"

text \<open>
  \<^item> The self-referential definition is accepted when it may see itself,
  \<^item> and rejected by the check in order.
  \<^item> Declarations in the wrong order (something is used before it is declared) are rejected.
  \<^item> In the right order, and without the negative cases, the check succeeds.

  One evaluation, with a time limit.
\<close>

ML \<open>
  val in_order_tests = \<^term>\<open>
    [decl_ok loop_env loop_decl,
     \<not> check_groups loop_env (set (map fst Cases_decls)) [(False, [loop_decl])],
     \<not> check_groups Cases {} (rev (without_neg Cases_groups)),
     check_groups Cases {} (without_neg Cases_groups)]\<close>;
  val result =
    Timeout.apply (Time.fromSeconds 120)
      (fn () => Code_Evaluation.dynamic_value_strict \<^context> in_order_tests) ();
  val _ = writeln (Syntax.string_of_term \<^context> result);
  val _ = \<^assert> (result aconv \<^term>\<open>[True, True, True, True]\<close>);
\<close>

end

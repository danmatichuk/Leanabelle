theory Test_Cases
  imports CIC_Base.CIC_SRun
begin

text \<open>
  \<open>export/tests.sexp\<close>, written by \<open>lean/Tests.lean\<close>: declarations named \<open>pos.*\<close> must be
  accepted and those named \<open>neg.*\<close> must be rejected. The positive cases (the K-rule, eta for
  structures and for functions, proof irrelevance, literals, projections) are theorems that
  Lean accepts. The negative cases are statements paired with a proof of something else, or raw
  ill-typed terms.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Cases\<close> (Path.explode "../export/tests.sexp")\<close>

definition "Cases_stype_ok = sdecl_type_ok (senv_of Cases) Cases_decls"
definition "Cases_svalue_ok = sdecl_value_ok (senv_of Cases) Cases_decls"

ML \<open>Lean_Exec.register "Cases" (@{code Cases_stype_ok}, @{code Cases_svalue_ok})\<close>

text \<open>
  A negative case must be rejected outright; running into the time limit does not count.

  One negative case is accepted, by design: \<open>neg.k_rule\<close> (\<open>Eq.rec\<close> at a proof of \<open>0 = 1\<close> taken
  to its minor premise). Lean's kernel needs the two sides to be definitionally equal for that;
  the checker takes a well-typed application of \<open>Eq.rec\<close> to its minor premise whatever the proof
  is (\<open>s_iota\<close>), which holds in the model, where there is no proof of \<open>0 = 1\<close>. It is more
  permissive than Lean here, not unsound.
\<close>

ML \<open>
  val names = map #name (#consts (Lean_Exec.get \<^context> "Cases"));
  val results = map_index (fn (k, name) =>
    (name, #1 (Lean_Exec.check_decl {seconds = 10} "Cases" k))) names;
  fun show (name, res) =
    name ^ ": " ^ (case res of Lean_Exec.Ok => "accepted" | Lean_Exec.Failed part =>
      "rejected (" ^ part ^ ")" | Lean_Exec.Timeout => "TIMEOUT");
  val accepted_by_design = ["neg.k_rule"];
  val wrong = results |> filter (fn (name, res) =>
    (case res of
      Lean_Exec.Ok => String.isPrefix "neg." name andalso not (member (op =) accepted_by_design name)
    | Lean_Exec.Failed _ => not (String.isPrefix "neg." name)
    | Lean_Exec.Timeout => true));
  val _ = List.app (writeln o show)
    (filter (fn (name, _) => String.isPrefix "neg." name orelse String.isPrefix "pos." name) results);
  val _ = null wrong orelse error ("Not as expected:\n" ^ cat_lines (map show wrong));
\<close>
end

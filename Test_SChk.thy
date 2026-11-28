theory Test_SChk
  imports CIC_SRun
begin

text \<open>
  The checker of \<open>CIC_SChk.thy\<close> on \<open>export/init1.sexp\<close> (185 declarations from Lean's \<open>Init\<close>).
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Init1\<close> (Path.explode "export/init1.sexp")\<close>

definition "Init1_stype_ok = sdecl_type_ok (senv_of Init1) Init1_decls"
definition "Init1_svalue_ok = sdecl_value_ok (senv_of Init1) Init1_decls"

ML \<open>Lean_Exec.register "Init1S" (@{code Init1_stype_ok}, @{code Init1_svalue_ok})\<close>

text \<open>Every evaluation is limited to a few seconds.\<close>

ML \<open>
  val names = map #name (#consts (Lean_Exec.get \<^context> "Init1"));
  val start = Timing.start ();
  val results = map_index (fn (k, name) =>
    (name, Lean_Exec.check_decl {seconds = 5} "Init1S" k)) names;
  val bad = filter (fn (_, (res, t)) => res <> Lean_Exec.Ok orelse t >= Time.fromMilliseconds 100) results;
  val _ = bad |> List.app (fn (name, (res, t)) =>
    writeln (name ^ ": " ^ (case res of Lean_Exec.Ok => "ok" | Lean_Exec.Failed part =>
      "FAILED (" ^ part ^ ")" | Lean_Exec.Timeout => "TIMEOUT") ^ ", " ^ Time.toString t ^ "s"));
  val n_ok = length (filter (fn (_, (res, _)) => res = Lean_Exec.Ok) results);
  val _ = writeln (string_of_int n_ok ^ " of " ^ string_of_int (length names) ^
    " declarations check (" ^ Time.toString (#elapsed (Timing.result start)) ^ "s)");
\<close>

end

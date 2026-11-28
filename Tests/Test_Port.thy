theory Test_Port
  imports CIC_Base.CIC_SRun
begin

text \<open>
  \<open>export/port.sexp\<close>, written by \<open>lean/Port.lean\<close>: commutativity of an addition defined with
  \<open>Nat.rec\<close>, stated and proved with \<open>Nat\<close> and \<open>Eq\<close> only (18 declarations).
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Port\<close> (Path.explode "../export/port.sexp")\<close>

definition "Port_stype_ok = sdecl_type_ok (senv_of Port) Port_decls"
definition "Port_svalue_ok = sdecl_value_ok (senv_of Port) Port_decls"

ML \<open>Lean_Exec.register "PortS" (@{code Port_stype_ok}, @{code Port_svalue_ok})\<close>

text \<open>Every evaluation is limited to a few seconds.\<close>

ML \<open>
  val names = map #name (#consts (Lean_Exec.get \<^context> "Port"));
  val start = Timing.start ();
  val results = map_index (fn (k, name) =>
    (name, Lean_Exec.check_decl {seconds = 5} "PortS" k)) names;
  val bad = filter (fn (_, (res, t)) => res <> Lean_Exec.Ok orelse t >= Time.fromMilliseconds 100) results;
  val _ = bad |> List.app (fn (name, (res, t)) =>
    writeln (name ^ ": " ^ (case res of Lean_Exec.Ok => "ok" | Lean_Exec.Failed part =>
      "FAILED (" ^ part ^ ")" | Lean_Exec.Timeout => "TIMEOUT") ^ ", " ^ Time.toString t ^ "s"));
  val n_ok = length (filter (fn (_, (res, _)) => res = Lean_Exec.Ok) results);
  val _ = writeln (string_of_int n_ok ^ " of " ^ string_of_int (length names) ^
    " declarations check (" ^ Time.toString (#elapsed (Timing.result start)) ^ "s)");
\<close>

end

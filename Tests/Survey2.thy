theory Survey2
  imports CIC_Port.CIC_Axioms
begin

text \<open>
  A broad test, not part of the session: \<open>export/survey2.sexp\<close>, written by \<open>lean/Survey2.lean\<close>,
  holds the first 150 theorems of \<open>Init.Data.Nat.Basic\<close> with what they depend on. The theory only
  reports which items check, which fail, and which cannot be placed because something they
  depend on is not available. Nothing is proved here; \<open>propext\<close> is declared without its proof.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>Sv\<close> (Path.explode "../export/survey2.sexp")\<close>

definition "sv_all = items_of Sv Sv_decls"
definition "sv_base = ext_ax base_senv (adecl_of Sv Sv_decls (Name STR ''propext''))"
definition "sv_sorted = sort_items (length sv_all) ((Name STR ''propext'') # base_name_list) sv_all"
definition "sv_seq = fst sv_sorted"

definition sv_check :: "integer \<Rightarrow> bool" where
  "sv_check k = (let n = nat_of_integer k in
     ok_item (foldl ext_item sv_base (take n sv_seq)) (sv_seq ! n))"
definition sv_name :: "integer \<Rightarrow> String.literal" where
  "sv_name k = name_lit (hd (item_names (sv_seq ! nat_of_integer k)))"
definition "sv_len = integer_of_nat (length sv_seq)"
definition "sv_left = map (name_lit \<circ> hd \<circ> item_names) (snd sv_sorted)"
definition "sv_missing = map name_lit (remdups (filter
  (\<lambda>c. c \<notin> list.set ((Name STR ''propext'') # concat (map item_names sv_all) @ base_name_list))
  (concat (map item_deps (snd sv_sorted)))))"

definition "sv_names = map (name_lit \<circ> hd \<circ> item_names) sv_seq"

ML \<open>
  structure Sv_Check = Proof_Data
  (
    type T = unit -> (int -> bool) * string list
    fun init _ () = raise Fail "Sv_Check"
  );
\<close>

ML \<open>
  val (check, names) =
    Code_Runtime.dynamic_value_strict (Sv_Check.get, Sv_Check.put, "Sv_Check.put") \<^context> NONE
      (fn _ => I) \<^term>\<open>(sv_check, sv_names)\<close> [];
  val n = length names;
  val start_all = Timing.start ();
  val bad = (0 upto n - 1) |> filter (fn k =>
    let
      val start = Timing.start ();
      val res =
        (case Exn.result (Timeout.apply (Time.fromSeconds 10) check) k of
          Exn.Res true => "ok"
        | Exn.Res false => "FAILED"
        | Exn.Exn (Timeout.TIMEOUT _) => "TIMEOUT"
        | Exn.Exn e => if Exn.is_interrupt e then "INTERRUPT" else Exn.reraise e);
      val t = #elapsed (Timing.result start);
      val _ =
        if res <> "ok" orelse t > Time.fromSeconds 1
        then writeln (nth names k ^ ": " ^ res ^ " (" ^ Time.toString t ^ "s)") else ();
    in res <> "ok" end);
  val _ = writeln (string_of_int (n - length bad) ^ " of " ^ string_of_int n ^
    " placed items check (" ^ Time.toString (#elapsed (Timing.result start_all)) ^ "s)");
\<close>

end

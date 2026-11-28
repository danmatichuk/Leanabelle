theory Test_NatLib3
  imports CIC_Axioms
begin

text \<open>
  \<open>export/natlib3.sexp\<close>, written by \<open>lean/NatLib3.lean\<close>: \<open>Nat.succ_ne_zero\<close>, whose proof uses
  \<open>False\<close>, \<open>Bool\<close> and their recursors (implemented in \<open>lean/Impl.lean\<close>), and \<open>propext\<close>.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>NatLib3\<close> (Path.explode "export/natlib3.sexp")\<close>

definition "n3_all = items_of NatLib3 NatLib3_decls"
definition "n3_sorted1 = sort_items (length n3_all) base_name_list n3_all"
definition "n3_items1 = fst n3_sorted1"
definition "n3_ax = adecl_of NatLib3 NatLib3_decls ''propext''"
definition "n3_sorted2 = sort_items (length n3_all)
  (''propext'' # concat (map item_names n3_items1) @ base_name_list) (snd n3_sorted1)"
definition "n3_items2 = fst n3_sorted2"

definition "n3_env1 = foldl ext_item base_senv n3_items1"
definition "n3_model1 = foldl add_item base_model n3_items1"
definition "n3_env2 = ext_ax n3_env1 n3_ax"
definition "n3_model2 = add_ax n3_model1 n3_ax"
definition "n3_env = foldl ext_item n3_env2 n3_items2"
definition "n3_model = foldl add_item n3_model2 n3_items2"

text \<open>Each item on its own first, with a time limit, to report what fails.\<close>
definition "n3_seq = n3_items1 @ n3_items2"
definition n3_check :: "integer \<Rightarrow> bool" where
  "n3_check k = (let n = nat_of_integer k; m = length n3_items1 in
     ok_item (if n < m then foldl ext_item base_senv (take n n3_items1)
              else foldl ext_item n3_env2 (take (n - m) n3_items2)) (n3_seq ! n))"
definition n3_name :: "integer \<Rightarrow> String.literal" where
  "n3_name k = String.implode (hd (item_names (n3_seq ! nat_of_integer k)))"
definition "n3_len = integer_of_nat (length n3_seq)"
definition "n3_left = map (String.implode \<circ> hd \<circ> item_names) (snd n3_sorted2)"

definition "n3_len_all = integer_of_nat (length n3_all)"
definition "n3_len1 = integer_of_nat (length n3_items1)"

ML \<open>
  fun timed name f =
    let val start = Timing.start ();
        val r = \<^try>\<open>string_of_int (Timeout.apply (Time.fromSeconds 20) f ())
          catch Timeout.TIMEOUT _ => "TIMEOUT"\<close>
    in writeln (name ^ ": " ^ r ^ " (" ^ Time.toString (#elapsed (Timing.result start)) ^ "s)") end;
  val _ = timed "all" (fn () => @{code n3_len_all});
  val _ = timed "items1" (fn () => @{code n3_len1});
\<close>

ML \<open>
  val n = @{code n3_len};
  val _ = writeln ("not placed: " ^ commas (@{code n3_left}));
  val start_all = Timing.start ();
  val bad = (0 upto n - 1) |> filter (fn k =>
    let
      val name = @{code n3_name} k;
      val start = Timing.start ();
      val res =
        \<^try>\<open>(if Timeout.apply (Time.fromSeconds 10) @{code n3_check} k then "ok" else "FAILED")
          catch Timeout.TIMEOUT _ => "TIMEOUT"\<close>;
      val t = #elapsed (Timing.result start);
      val _ =
        if res <> "ok" orelse t > Time.fromMilliseconds 500
        then writeln (name ^ ": " ^ res ^ " (" ^ Time.toString t ^ "s)") else ();
    in res <> "ok" end);
  val _ = writeln (string_of_int (n - length bad) ^ " of " ^ string_of_int n ^ " items check (" ^
    Time.toString (#elapsed (Timing.result start_all)) ^ "s)");
\<close>

lemma n3_placed: "snd n3_sorted2 = []"
  by eval

section \<open>Before the axiom\<close>

lemma n3_ok1: "ok_items base_senv n3_items1"
  by eval

lemma n3_inv1: "inv n3_model1 n3_env1"
  unfolding n3_model1_def n3_env1_def using n3_ok1 by (rule inv_port_items)

section \<open>The axiom\<close>

lemma n3_ok_ax: "ok_ax n3_env1 n3_ax"
  by eval

local_setup \<open>Lean_Port.value @{thm n3_inv1} "Iff" \<^binding>\<open>n3_iff\<close>\<close>
local_setup \<open>Lean_Port.eval_eq \<^binding>\<open>n3_ax_ty\<close> \<^term>\<open>Rep_tm (snd (snd n3_ax))\<close>\<close>

lemma n3_iffV: "m_const n3_model1 ''Iff'' [] = iffV"
  by (simp add: n3_iff iffV_def sortV_def)

lemma n3_ax_holds: "0 \<in> elts (sem n3_model1 \<sigma> \<rho> (snd (snd n3_ax)))"
  using propext_holds
  by (simp add: sem_rep n3_ax_ty n3_iffV inv_base_consts[OF n3_inv1] sortV_def)

lemma n3_inv2: "inv n3_model2 n3_env2"
  unfolding n3_model2_def n3_env2_def using n3_inv1 n3_ok_ax n3_ax_holds by (rule inv_ax')

section \<open>After the axiom\<close>

lemma n3_ok2: "ok_items n3_env2 n3_items2"
  by eval

lemma n3_inv: "inv n3_model n3_env"
  unfolding n3_model_def n3_env_def using n3_inv2 n3_ok2 by (rule inv_items)

section \<open>In HOL\<close>

local_setup \<open>Lean_Port.value @{thm n3_inv} "False" \<^binding>\<open>n3_false\<close>\<close>

lemma n3_False [lean_emb]: "PRP (m_const n3_model ''False'' []) False"
  by (simp add: n3_false sortV_def falseV_PRP)

local_setup \<open>Lean_Port.theorem @{thm n3_inv} "nsucc_ne_zero" \<^binding>\<open>lean_succ_ne_zero\<close>\<close>

thm lean_succ_ne_zero

end

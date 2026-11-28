theory Test_NatLib4
  imports CIC_Axioms
begin

text \<open>
  \<open>export/natlib4.sexp\<close>, written by \<open>lean/NatLib4.lean\<close>: theorems whose statements or proofs
  use \<open>And\<close>, \<open>Or\<close>, \<open>Exists\<close>, \<open>HEq\<close>, \<open>Decidable\<close> and recursors of structures.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>NatLib4\<close> (Path.explode "export/natlib4.sexp")\<close>

definition "n4_all = items_of NatLib4 NatLib4_decls"
definition "n4_sorted1 = sort_items (length n4_all) base_name_list n4_all"
definition "n4_items1 = fst n4_sorted1"
definition "n4_ax = adecl_of NatLib4 NatLib4_decls ''propext''"
definition "n4_sorted2 = sort_items (length n4_all)
  (''propext'' # concat (map item_names n4_items1) @ base_name_list) (snd n4_sorted1)"
definition "n4_items2 = fst n4_sorted2"

definition "n4_env1 = foldl ext_item base_senv n4_items1"
definition "n4_model1 = foldl add_item base_model n4_items1"
definition "n4_env2 = ext_ax n4_env1 n4_ax"
definition "n4_model2 = add_ax n4_model1 n4_ax"
definition "n4_env = foldl ext_item n4_env2 n4_items2"
definition "n4_model = foldl add_item n4_model2 n4_items2"

text \<open>Each item on its own first, with a time limit, to report what fails (diagnostic).\<close>
definition "n4_seq = n4_items1 @ n4_items2"
definition n4_check :: "integer \<Rightarrow> bool" where
  "n4_check k = (let n = nat_of_integer k; m = length n4_items1 in
     ok_item (if n < m then foldl ext_item base_senv (take n n4_items1)
              else foldl ext_item n4_env2 (take (n - m) n4_items2)) (n4_seq ! n))"
definition n4_name :: "integer \<Rightarrow> String.literal" where
  "n4_name k = String.implode (hd (item_names (n4_seq ! nat_of_integer k)))"
definition "n4_len = integer_of_nat (length n4_seq)"
definition "n4_left = map (String.implode \<circ> hd \<circ> item_names) (snd n4_sorted2)"

ML \<open>
  val n = @{code n4_len};
  val _ = writeln ("not placed: " ^ commas (@{code n4_left}));
  val start_all = Timing.start ();
  val bad = (0 upto n - 1) |> filter (fn k =>
    let
      val name = @{code n4_name} k;
      val start = Timing.start ();
      val res =
        (case Exn.result (Timeout.apply (Time.fromSeconds 10) @{code n4_check}) k of
          Exn.Res true => "ok"
        | Exn.Res false => "FAILED"
        | Exn.Exn (Timeout.TIMEOUT _) => "TIMEOUT"
        | Exn.Exn e => if Exn.is_interrupt e then "INTERRUPT" else Exn.reraise e);
      val t = #elapsed (Timing.result start);
      val _ =
        if res <> "ok" orelse t > Time.fromMilliseconds 500
        then writeln (name ^ ": " ^ res ^ " (" ^ Time.toString t ^ "s)") else ();
    in res <> "ok" end);
  val _ = writeln (string_of_int (n - length bad) ^ " of " ^ string_of_int n ^ " items check (" ^
    Time.toString (#elapsed (Timing.result start_all)) ^ "s)");
\<close>

lemma n4_placed: "snd n4_sorted2 = []"
  by eval

section \<open>Before the axiom\<close>

lemma n4_ok1: "ok_items base_senv n4_items1"
  by eval

lemma n4_inv1: "inv n4_model1 n4_env1"
  unfolding n4_model1_def n4_env1_def using n4_ok1 by (rule inv_port_items)

section \<open>The axiom\<close>

lemma n4_ok_ax: "ok_ax n4_env1 n4_ax"
  by eval

local_setup \<open>Lean_Port.value @{thm n4_inv1} "Iff" \<^binding>\<open>n4_iff\<close>\<close>
local_setup \<open>Lean_Port.eval_eq \<^binding>\<open>n4_ax_ty\<close> \<^term>\<open>Rep_tm (snd (snd n4_ax))\<close>\<close>

lemma n4_iffV: "m_const n4_model1 ''Iff'' [] = iffV"
  by (simp add: n4_iff iffV_def sortV_def)

lemma n4_ax_holds: "0 \<in> elts (sem n4_model1 \<sigma> \<rho> (snd (snd n4_ax)))"
  using propext_holds
  by (simp add: sem_rep n4_ax_ty n4_iffV inv_base_consts[OF n4_inv1] sortV_def)

lemma n4_inv2: "inv n4_model2 n4_env2"
  unfolding n4_model2_def n4_env2_def using n4_inv1 n4_ok_ax n4_ax_holds by (rule inv_ax')

section \<open>After the axiom\<close>

lemma n4_ok2: "ok_items n4_env2 n4_items2"
  by eval

lemma n4_inv: "inv n4_model n4_env"
  unfolding n4_model_def n4_env_def using n4_inv2 n4_ok2 by (rule inv_items)

section \<open>The connectives in this model\<close>

lemma sortV_0: "sortV 0 = Props"
  by (simp add: sortV_def)

local_setup \<open>Lean_Port.value @{thm n4_inv} "False" \<^binding>\<open>n4_false\<close>\<close>
local_setup \<open>Lean_Port.value @{thm n4_inv} "Or" \<^binding>\<open>n4_or\<close>\<close>
local_setup \<open>Lean_Port.value @{thm n4_inv} "And" \<^binding>\<open>n4_and\<close>\<close>
local_setup \<open>Lean_Port.eval_eq \<^binding>\<open>n4_ex\<close>
  \<^term>\<open>map_option (\<lambda>(ps, v, h). (ps, Rep_tm v)) (s_defn n4_env ''Exists'')\<close>\<close>

lemma n4_False [lean_emb]: "PRP (m_const n4_model ''False'' []) False"
  by (simp add: n4_false sortV_0 falseV_PRP)

lemma n4_Or [lean_emb]:
  "PRP A p \<Longrightarrow> PRP B q \<Longrightarrow> PRP (aapp (aapp (m_const n4_model ''Or'' []) A) B) (p \<or> q)"
  using orV_PRP[of A p B q] by (simp add: n4_or sortV_0 orV_def)

lemma n4_And [lean_emb]:
  "PRP A p \<Longrightarrow> PRP B q \<Longrightarrow> PRP (aapp (aapp (m_const n4_model ''And'' []) A) B) (p \<and> q)"
  using andV_PRP[of A p B q] by (simp add: n4_and sortV_0 andV_def)

lemma n4_exV: "m_const n4_model ''Exists'' [n] = exV n"
proof -
  from n4_ex obtain v h where d: "s_defn n4_env ''Exists'' = Some ([''u''], v, h)"
    by (auto split: prod.splits)
  from n4_inv have "defs_ok n4_model n4_env" by (simp add: inv_def)
  from defs_okD2[OF this d, of "[level.Param ''u'']" "\<lambda>_. n" "\<lambda>_. 0"] n4_ex d
  show ?thesis
    by (simp add: sem_rep exV_def sortV_0)
qed

lemma n4_Ex [lean_emb]:
  "tyemb T e \<Longrightarrow> T \<in> elts (sortV u) \<Longrightarrow> (\<And>x a. EMB x T e a \<Longrightarrow> PRP (F x) (Q a)) \<Longrightarrow>
   PRP (aapp (aapp (m_const n4_model ''Exists'' [u]) T) (alam T F)) (\<exists>a. Q a)"
  unfolding n4_exV by (rule exV_PRP)

section \<open>In HOL\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm n4_inv}
     [(Constant, "nadd", \<^binding>\<open>nadd\<close>), (Constant, "nmul", \<^binding>\<open>nmul\<close>),
      (Theorem, "nadd_zero", \<^binding>\<open>nadd_zero\<close>), (Theorem, "nadd_succ", \<^binding>\<open>nadd_succ\<close>),
      (Theorem, "nmul_zero", \<^binding>\<open>nmul_zero\<close>), (Theorem, "nmul_succ", \<^binding>\<open>nmul_succ\<close>),
      (Theorem, "nsucc_inj", \<^binding>\<open>nsucc_inj\<close>),
      (Theorem, "nadd_left_cancel", \<^binding>\<open>nadd_left_cancel\<close>),
      (Theorem, "nmul_eq_zero", \<^binding>\<open>nmul_eq_zero\<close>),
      (Theorem, "nexists_eq_succ", \<^binding>\<open>nexists_eq_succ\<close>),
      (Theorem, "nand_swap", \<^binding>\<open>nand_swap\<close>),
      (Theorem, "nadd_eq_zero", \<^binding>\<open>nadd_eq_zero\<close>)]
  end
\<close>

lemma nadd_eq: "nadd n m = n + m"
  by (induction m) (simp_all add: nadd_zero nadd_succ)

lemma nmul_eq: "nmul n m = n * m"
  by (induction m) (simp_all add: nmul_zero nmul_succ nadd_eq)

text \<open>The theorems of Lean's library, as statements about HOL's operations.\<close>
lemmas lean_nat4 =
  nsucc_inj nadd_left_cancel[unfolded nadd_eq] nmul_eq_zero[unfolded nmul_eq]
  nexists_eq_succ nand_swap nadd_eq_zero[unfolded nadd_eq]

thm lean_nat4

end

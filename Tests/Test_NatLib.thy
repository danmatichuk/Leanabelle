theory Test_NatLib
  imports CIC_Port.CIC_Bridge
begin

text \<open>
  \<open>export/natlib.sexp\<close>, written by \<open>lean/NatLib.lean\<close>: theorems of Lean's library about
  addition, multiplication and subtraction of natural numbers, with everything they depend on.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>NatLib\<close> (Path.explode "../export/natlib.sexp")\<close>

definition nl_items :: "item list" where
  "nl_items = items_of NatLib NatLib_decls"

definition "nl_env = foldl ext_item base_senv nl_items"
definition "nl_model = foldl add_item base_model nl_items"

text \<open>Each item on its own first, with a time limit, to report what fails.\<close>
definition nl_check :: "integer \<Rightarrow> bool" where
  "nl_check k = (let n = nat_of_integer k in
     ok_item (foldl ext_item base_senv (take n nl_items)) (nl_items ! n))"

definition nl_name :: "integer \<Rightarrow> String.literal" where
  "nl_name k = String.implode (case nl_items ! nat_of_integer k of
     Def (c, _) \<Rightarrow> c | Struct (S, _) \<Rightarrow> S)"

definition "nl_len = integer_of_nat (length nl_items)"

ML \<open>
  val n = @{code nl_len};
  val start_all = Timing.start ();
  val bad = (0 upto n - 1) |> filter (fn k =>
    let
      val name = @{code nl_name} k;
      val start = Timing.start ();
      val res =
        \<^try>\<open>(if Timeout.apply (Time.fromSeconds 10) @{code nl_check} k then "ok" else "FAILED")
          catch Timeout.TIMEOUT _ => "TIMEOUT"\<close>;
      val t = #elapsed (Timing.result start);
      val _ =
        if res <> "ok" orelse t > Time.fromMilliseconds 500
        then writeln (name ^ ": " ^ res ^ " (" ^ Time.toString t ^ "s)") else ();
    in res <> "ok" end);
  val _ = writeln (string_of_int (n - length bad) ^ " of " ^ string_of_int n ^ " items check (" ^
    Time.toString (#elapsed (Timing.result start_all)) ^ "s)");
\<close>

lemma nl_ok: "ok_items base_senv nl_items"
  by eval

lemma nl_inv: "inv nl_model nl_env"
  unfolding nl_model_def nl_env_def using nl_ok by (rule inv_port_items)

section \<open>In HOL\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm nl_inv}
     [(Constant, "nadd", \<^binding>\<open>nadd\<close>), (Constant, "nmul", \<^binding>\<open>nmul\<close>),
      (Constant, "nsub", \<^binding>\<open>nsub\<close>), (Constant, "npred", \<^binding>\<open>npred\<close>),
      (Theorem, "nadd_zero", \<^binding>\<open>nadd_zero\<close>), (Theorem, "nadd_succ", \<^binding>\<open>nadd_succ\<close>),
      (Theorem, "nmul_zero", \<^binding>\<open>nmul_zero\<close>), (Theorem, "nmul_succ", \<^binding>\<open>nmul_succ\<close>),
      (Theorem, "npred_zero", \<^binding>\<open>npred_zero\<close>), (Theorem, "npred_succ", \<^binding>\<open>npred_succ\<close>),
      (Theorem, "nsub_zero", \<^binding>\<open>nsub_zero\<close>), (Theorem, "nsub_succ", \<^binding>\<open>nsub_succ\<close>),
      (Theorem, "nadd_comm", \<^binding>\<open>nadd_comm\<close>), (Theorem, "nadd_assoc", \<^binding>\<open>nadd_assoc\<close>),
      (Theorem, "nmul_comm", \<^binding>\<open>nmul_comm\<close>),
      (Theorem, "nleft_distrib", \<^binding>\<open>nleft_distrib\<close>),
      (Theorem, "nsub_self", \<^binding>\<open>nsub_self\<close>)]
  end
\<close>

text \<open>Lean's operations are HOL's, by their equations.\<close>
lemma nadd_eq: "nadd n m = n + m"
  by (induction m) (simp_all add: nadd_zero nadd_succ)

lemma nmul_eq: "nmul n m = n * m"
  by (induction m) (simp_all add: nmul_zero nmul_succ nadd_eq)

lemma npred_eq: "npred n = n - 1"
  by (cases n) (simp_all add: npred_zero npred_succ)

lemma nsub_eq: "nsub n m = n - m"
  by (induction m) (simp_all add: nsub_zero nsub_succ npred_eq)

text \<open>The theorems of Lean's library, as statements about HOL's operations.\<close>
lemmas lean_nat =
  nadd_comm[unfolded nadd_eq] nadd_assoc[unfolded nadd_eq] nmul_comm[unfolded nmul_eq]
  nleft_distrib[unfolded nadd_eq nmul_eq] nsub_self[unfolded nsub_eq]

thm lean_nat

end

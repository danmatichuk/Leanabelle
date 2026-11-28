theory Test_AddComm
  imports CIC_Port.CIC_Bridge
begin

text \<open>
  \<open>export/addcomm.sexp\<close>, written by \<open>lean/Cone.lean\<close>: \<open>Nat.add_comm\<close> of Lean's library, with
  everything it depends on, including the structures \<open>HAdd\<close>, \<open>Add\<close>, \<open>OfNat\<close>, \<open>PProd\<close> and
  \<open>PUnit\<close>.
\<close>

local_setup \<open>Lean_Exec.import \<^binding>\<open>AddComm\<close> (Path.explode "../export/addcomm.sexp")\<close>

definition ac_items :: "item list" where
  "ac_items = items_of AddComm AddComm_decls"

definition "ac_env = foldl ext_item base_senv ac_items"
definition "ac_model = foldl add_item base_model ac_items"

text \<open>The step that is computed: the definitions and structures check, in order.\<close>
lemma ac_ok: "ok_items base_senv ac_items"
  by eval

lemma ac_inv: "inv ac_model ac_env"
  unfolding ac_model_def ac_env_def using ac_ok by (rule inv_port_items)

section \<open>In HOL\<close>

local_setup \<open>Lean_Port.constant @{thm ac_inv} "nadd" \<^binding>\<open>nadd\<close>\<close>
local_setup \<open>Lean_Port.theorem @{thm ac_inv} "nadd_zero" \<^binding>\<open>nadd_zero\<close>\<close>
local_setup \<open>Lean_Port.theorem @{thm ac_inv} "nadd_succ" \<^binding>\<open>nadd_succ\<close>\<close>
local_setup \<open>Lean_Port.theorem @{thm ac_inv} "nadd_comm" \<^binding>\<open>nadd_comm\<close>\<close>

thm nadd_zero nadd_succ nadd_comm

text \<open>Lean's addition is HOL's, by its two equations.\<close>
lemma nadd_add: "nadd n m = n + m"
  by (induction m) (simp_all add: nadd_zero nadd_succ)

text \<open>Lean's \<open>Nat.add_comm\<close>, as a statement about HOL's addition.\<close>
theorem lean_add_comm: "(n::nat) + m = m + n"
  using nadd_comm[of n m] by (simp only: nadd_add)

end

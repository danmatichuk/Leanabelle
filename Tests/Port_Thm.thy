theory Port_Thm
  imports Test_Port CIC_Port.CIC_Bridge
begin

text \<open>
  The first ported results: properties of the addition that \<open>lean/Port.lean\<close> defines with
  \<open>Nat.rec\<close>, obtained from the Lean proofs by running the checker.
\<close>

definition port_ds :: "ddecl list" where
  "port_ds = map (ddecl_of Port) (drop 7 Port_decls)"

definition "port_env = foldl ext1 base_senv port_ds"
definition "port_model = foldl add1 base_model port_ds"

text \<open>The step that is computed: the declarations after \<open>Nat\<close> and \<open>Eq\<close> check, in order.\<close>
lemma port_ok: "ok_all base_senv port_ds"
  by eval

text \<open>
  A control: with the proof of \<open>zero_myadd\<close> in place of the proof of \<open>myadd_comm\<close>, the check
  fails.
\<close>
lemma "fst (port_ds ! 7) = (Name STR ''myadd_comm'')"
  by eval

lemma "\<not> ok_all base_senv (port_ds[7 :=
    case port_ds ! 7 of (c, ps, ty, v, h) \<Rightarrow> (c, ps, ty, the_tm Port_val11, h)])"
  by eval

lemma port_inv: "inv port_model port_env"
  unfolding port_model_def port_env_def using port_ok by (rule inv_port)

section \<open>The definitions and theorems in HOL\<close>

local_setup \<open>Lean_Port.define @{thm port_inv} "myadd" \<^binding>\<open>myadd\<close>\<close>
local_setup \<open>Lean_Port.define @{thm port_inv} "mydouble" \<^binding>\<open>mydouble\<close>\<close>

local_setup \<open>Lean_Port.theorem @{thm port_inv} "myadd_comm" \<^binding>\<open>myadd_comm\<close>\<close>
local_setup \<open>Lean_Port.theorem @{thm port_inv} "myadd_assoc" \<^binding>\<open>myadd_assoc\<close>\<close>
local_setup \<open>Lean_Port.theorem @{thm port_inv} "mydouble_congr" \<^binding>\<open>mydouble_congr\<close>\<close>

thm myadd_def mydouble_def
thm myadd_comm myadd_assoc mydouble_congr

text \<open>The definitions are the expected functions.\<close>
lemma myadd_add: "myadd n m = n + m"
  by (induction m) (simp_all add: myadd_def)

lemma "mydouble n = n + n"
  by (simp add: mydouble_def myadd_add)

end

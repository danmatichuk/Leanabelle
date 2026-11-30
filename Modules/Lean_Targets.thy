theory Lean_Targets
  imports Lean_Lemmas
begin

text \<open>
  Porting from the chain of modules. The last two modules are ours: the operations of \<open>Nat\<close> as
  plain constants (\<open>lean/Ops.lean\<close>), and the theorems to port, restated with them
  (\<open>lean/Targets.lean\<close>). A restated theorem is proved in Lean by the library's theorem, which
  is in the chain by its statement; so porting a theorem costs the check of that one step.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Ops\<close> "../export/mod/Ops.sexp" "../plans/Ops.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Targets\<close> "../export/mod/Targets.sexp" "../plans/Targets.plan"\<close>

text \<open>The connectives of the chain, and its operations of \<open>Nat\<close> as those of HOL.\<close>
local_setup \<open>fn lthy => Lean_Setup.chain \<^binding>\<open>L\<close> (#inv (Lean_Module.current lthy)) lthy\<close>

thm L_ops

local_setup \<open>fn lthy =>
  let open Lean_Port in
    port (#inv (Lean_Module.current lthy))
     [(Theorem, "Nat.add_comm", \<^binding>\<open>add_comm\<close>),
      (Theorem, "Nat.add_assoc", \<^binding>\<open>add_assoc\<close>),
      (Theorem, "Nat.mul_comm", \<^binding>\<open>mul_comm\<close>),
      (Theorem, "Nat.left_distrib", \<^binding>\<open>left_distrib\<close>),
      (Theorem, "Nat.sub_self", \<^binding>\<open>sub_self\<close>),
      (Theorem, "Nat.add_sub_cancel", \<^binding>\<open>add_sub_cancel\<close>),
      (Theorem, "Nat.succ_ne_zero", \<^binding>\<open>succ_ne_zero\<close>),
      (Theorem, "Nat.lt_irrefl", \<^binding>\<open>lt_irrefl\<close>),
      (Theorem, "Nat.le_antisymm", \<^binding>\<open>le_antisymm\<close>),
      (Theorem, "Nat.le_total", \<^binding>\<open>le_total\<close>),
      (Theorem, "Nat.lt_or_ge", \<^binding>\<open>lt_or_ge\<close>),
      (Theorem, "Nat.pos_of_ne_zero", \<^binding>\<open>pos_of_ne_zero\<close>),
      (Theorem, "Nat.le_of_lt_succ", \<^binding>\<open>le_of_lt_succ\<close>),
      (Theorem, "Nat.add_le_add", \<^binding>\<open>add_le_add\<close>),
      (Theorem, "Nat.pow_succ", \<^binding>\<open>pow_succ\<close>),
      (Theorem, "Nat.pow_le_pow_left", \<^binding>\<open>pow_le_pow_left\<close>),
      (Theorem, "Nat.min_comm", \<^binding>\<open>min_comm\<close>),
      (Theorem, "Nat.le_max_left", \<^binding>\<open>le_max_left\<close>),
      (Theorem, "Nat.dvd_refl", \<^binding>\<open>dvd_refl\<close>),
      (Theorem, "Nat.dvd_trans", \<^binding>\<open>dvd_trans\<close>),
      (Theorem, "Nat.dvd_mul_right", \<^binding>\<open>dvd_mul_right\<close>),
      (Theorem, "Nat.pred_le", \<^binding>\<open>pred_le\<close>),
      (Theorem, "Nat.sub_le", \<^binding>\<open>sub_le\<close>),
      (Theorem, "Nat.pow_zero", \<^binding>\<open>pow_zero\<close>)]
    lthy
  end
\<close>

lemmas lean_targets =
  add_comm add_assoc mul_comm left_distrib sub_self add_sub_cancel succ_ne_zero lt_irrefl
  le_antisymm le_total lt_or_ge pos_of_ne_zero le_of_lt_succ add_le_add
  pow_succ pow_le_pow_left min_comm le_max_left dvd_refl dvd_trans dvd_mul_right pred_le sub_le
  pow_zero

thm lean_targets

end

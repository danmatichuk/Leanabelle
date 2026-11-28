theory Test_Ops
  imports CIC_Port.CIC_Axioms
begin

text \<open>
  Theorems of Lean's library by their own names, with nothing written for them on the Lean side:
  \<open>export/natlib6.sexp\<close> is written by \<open>lean/NatLib6.lean\<close>, which only lists the names. The
  export has every statement restated without type classes, over plain constants for the
  operations of \<open>Nat\<close>; the setup shows that those constants are the operations of HOL, and a
  ported theorem is stated with these.
\<close>

local_setup \<open>Lean_Setup.setup \<^binding>\<open>N6\<close> "../export/natlib6.sexp"\<close>

thm N6_ops

local_setup \<open>
  let open Lean_Port in
    port @{thm N6_inv}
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
      (Theorem, "Nat.add_le_add", \<^binding>\<open>add_le_add\<close>)]
  end
\<close>

lemmas lean_nat6 =
  add_comm add_assoc mul_comm left_distrib sub_self add_sub_cancel succ_ne_zero lt_irrefl
  le_antisymm le_total lt_or_ge pos_of_ne_zero le_of_lt_succ add_le_add

thm lean_nat6

section \<open>Powers, minimum and maximum, divisibility, predecessor\<close>

text \<open>\<open>export/natlib7.sexp\<close>, written by \<open>lean/NatLib7.lean\<close>.\<close>

text \<open>Setup and porting in one step, which is faster.\<close>

local_setup \<open>
  let open Lean_Port in
    Lean_Setup.setup_port \<^binding>\<open>N7\<close> "../export/natlib7.sexp"
     [(Theorem, "Nat.pow_succ", \<^binding>\<open>pow_succ\<close>),
      (Theorem, "Nat.pow_le_pow_left", \<^binding>\<open>pow_le_pow_left\<close>),
      (Theorem, "Nat.min_comm", \<^binding>\<open>min_comm\<close>),
      (Theorem, "Nat.le_max_left", \<^binding>\<open>le_max_left\<close>),
      (Theorem, "Nat.dvd_refl", \<^binding>\<open>dvd_refl\<close>),
      (Theorem, "Nat.dvd_trans", \<^binding>\<open>dvd_trans\<close>),
      (Theorem, "Nat.dvd_mul_right", \<^binding>\<open>dvd_mul_right\<close>),
      (Theorem, "Nat.pred_le", \<^binding>\<open>pred_le\<close>),
      (Theorem, "Nat.sub_le", \<^binding>\<open>sub_le\<close>),
      (Theorem, "Nat.pow_zero", \<^binding>\<open>pow_zero\<close>)]
  end
\<close>

lemmas lean_nat7 =
  pow_succ pow_le_pow_left min_comm le_max_left dvd_refl dvd_trans dvd_mul_right pred_le sub_le pow_zero

thm lean_nat7

end

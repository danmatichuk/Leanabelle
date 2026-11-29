/-
The theorems to port, restated without type classes (`#restate`, `ImplGen.lean`). This is the
last module of the chain that `Modules.lean` exports; adding a target changes only this module.

  LEAN_PATH=. lean -o Targets.olean Targets.lean
-/
import ImplGen

#restate Nat.add_comm Nat.add_assoc Nat.mul_comm Nat.left_distrib Nat.sub_self Nat.add_sub_cancel
  Nat.succ_ne_zero Nat.lt_irrefl Nat.le_antisymm Nat.le_total Nat.lt_or_ge Nat.pos_of_ne_zero
  Nat.le_of_lt_succ Nat.add_le_add Nat.pow_succ Nat.pow_le_pow_left Nat.min_comm Nat.le_max_left
  Nat.dvd_refl Nat.dvd_trans Nat.dvd_mul_right Nat.pred_le Nat.sub_le Nat.pow_zero

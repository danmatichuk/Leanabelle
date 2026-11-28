/-
More theorems of Lean's library by name: powers, minimum and maximum, divisibility, predecessor.

  LEAN_PATH=. lean NatLib7.lean      (writes ../export/natlib7.sexp)
-/
import ImplGen

#port_dump "../export/natlib7.sexp" Nat.pow_succ Nat.pow_le_pow_left Nat.min_comm
  Nat.le_max_left Nat.dvd_refl Nat.dvd_trans Nat.dvd_mul_right Nat.pred_le Nat.sub_le
  Nat.pow_zero

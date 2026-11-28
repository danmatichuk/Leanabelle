/-
Theorems of Lean's library by their own names, with no wrappers written here: `#port_dump`
restates them without type classes (`ImplGen.lean`, `Ops.lean`).

  LEAN_PATH=. lean NatLib6.lean      (writes ../export/natlib6.sexp)
-/
import ImplGen

#port_dump "../export/natlib6.sexp" Nat.add_comm Nat.add_assoc Nat.mul_comm Nat.left_distrib
  Nat.sub_self Nat.add_sub_cancel Nat.succ_ne_zero Nat.lt_irrefl Nat.le_antisymm Nat.le_total
  Nat.lt_or_ge Nat.pos_of_ne_zero Nat.le_of_lt_succ Nat.add_le_add

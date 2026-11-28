/-
The order on `Nat`. `Nat.le` is an inductive predicate; it is implemented in `Impl.lean`.

  LEAN_PATH=. lean NatLe.lean        (writes ../export/natle.sexp)
-/
import Dump
import Impl
open Lean Elab Command

def nle (n m : Nat) : Prop := n ≤ m

theorem nle_refl (n : Nat) : nle n n := Nat.le_refl n
theorem nle_step (n m : Nat) : nle n m → nle n (Nat.succ m) := Nat.le_succ_of_le
theorem nle_zero (n : Nat) : nle n Nat.zero → n = Nat.zero := Nat.eq_zero_of_le_zero
theorem nle_succ (n m : Nat) : nle n (Nat.succ m) → nle n m ∨ n = Nat.succ m :=
  Nat.le_or_eq_of_le_succ
theorem nle_trans (n m k : Nat) : nle n m → nle m k → nle n k := Nat.le_trans
theorem nle_antisymm (n m : Nat) : nle n m → nle m n → n = m := Nat.le_antisymm
theorem nle_total (n m : Nat) : nle n m ∨ nle m n := Nat.le_total n m

elab "#dump_natle" : command => do
  dumpTo (← getEnv) "../export/natle.sexp"
    (implRoots ++ [``nle_refl, ``nle_step, ``nle_zero, ``nle_succ, ``nle_trans, ``nle_antisymm,
      ``nle_total])

#dump_natle

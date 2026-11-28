/-
Theorems of Lean's library whose statements or proofs use `And`, `Or`, `Exists`, `Decidable`
and recursors of structures, which are implemented in `Impl.lean`.

  LEAN_PATH=. lean NatLib4.lean      (writes ../export/natlib4.sexp)
-/
import Dump
import Impl
open Lean Elab Command

def nadd (n m : Nat) : Nat := n + m
def nmul (n m : Nat) : Nat := n * m

theorem nadd_zero (n : Nat) : nadd n Nat.zero = n := rfl
theorem nadd_succ (n m : Nat) : nadd n (Nat.succ m) = Nat.succ (nadd n m) := rfl
theorem nmul_zero (n : Nat) : nmul n Nat.zero = Nat.zero := rfl
theorem nmul_succ (n m : Nat) : nmul n (Nat.succ m) = nadd (nmul n m) n := rfl

theorem nsucc_inj (n m : Nat) : Nat.succ n = Nat.succ m → n = m := Nat.succ.inj
theorem nadd_left_cancel (n m k : Nat) : nadd n m = nadd n k → m = k := Nat.add_left_cancel
theorem nmul_eq_zero (m n : Nat) : nmul m n = Nat.zero → m = Nat.zero ∨ n = Nat.zero :=
  Nat.mul_eq_zero.mp
theorem nexists_eq_succ (n : Nat) : (n = Nat.zero → False) → ∃ k, n = Nat.succ k :=
  Nat.exists_eq_succ_of_ne_zero
theorem nand_swap (n m : Nat) : n = Nat.zero ∧ m = Nat.zero → m = Nat.zero ∧ n = Nat.zero :=
  fun h => ⟨h.2, h.1⟩
theorem nadd_eq_zero (m n : Nat) : nadd m n = Nat.zero → m = Nat.zero ∧ n = Nat.zero :=
  Nat.add_eq_zero_iff.mp

elab "#dump_natlib4" : command => do
  dumpTo (← getEnv) "../export/natlib4.sexp"
    (implRoots ++ [``nadd_zero, ``nadd_succ, ``nmul_zero, ``nmul_succ, ``nsucc_inj,
      ``nadd_left_cancel, ``nmul_eq_zero, ``nexists_eq_succ, ``nand_swap, ``nadd_eq_zero])

#dump_natlib4

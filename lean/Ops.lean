/-
The operations and relations of `Nat` as plain constants, for stating theorems without type
classes: `n + m` is `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) n m`, which has no direct
counterpart in HOL, while `Port.nadd n m` is a function on numbers. `#port_dump` (`ImplGen.lean`)
restates theorems with these constants.

Each constant comes with theorems that determine it; on the HOL side they show that it is the
operation of HOL (`lean_setup.ML`).

It imports only the modules it needs, since it is exported as a module itself (`Modules.lean`).

  lean -o Ops.olean Ops.lean
-/
prelude
import Init.Data.Nat.Basic
import Init.Data.Nat.MinMax

namespace Port

def nadd (n m : Nat) : Nat := n + m
def nmul (n m : Nat) : Nat := n * m
def npred (n : Nat) : Nat := Nat.pred n
def nsub (n m : Nat) : Nat := n - m
def nle (n m : Nat) : Prop := n ≤ m
def nlt (n m : Nat) : Prop := n < m
def npow (n m : Nat) : Nat := n ^ m
def nmin (n m : Nat) : Nat := min n m
def nmax (n m : Nat) : Nat := max n m

theorem nadd_zero (n : Nat) : nadd n Nat.zero = n := rfl
theorem nadd_succ (n m : Nat) : nadd n (Nat.succ m) = Nat.succ (nadd n m) := rfl

theorem nmul_zero (n : Nat) : nmul n Nat.zero = Nat.zero := rfl
theorem nmul_succ (n m : Nat) : nmul n (Nat.succ m) = nadd (nmul n m) n := rfl

theorem npred_zero : npred Nat.zero = Nat.zero := rfl
theorem npred_succ (n : Nat) : npred (Nat.succ n) = n := rfl

theorem nsub_zero (n : Nat) : nsub n Nat.zero = n := rfl
theorem nsub_succ (n m : Nat) : nsub n (Nat.succ m) = npred (nsub n m) := rfl

theorem nle_refl (n : Nat) : nle n n := Nat.le_refl n
theorem nle_step (n m : Nat) : nle n m → nle n (Nat.succ m) := Nat.le_succ_of_le
theorem nle_zero (n : Nat) : nle n Nat.zero → n = Nat.zero := Nat.eq_zero_of_le_zero
theorem nle_succ (n m : Nat) : nle n (Nat.succ m) → nle n m ∨ n = Nat.succ m :=
  Nat.le_or_eq_of_le_succ

theorem nlt_dest (n m : Nat) : nlt n m → nle (Nat.succ n) m := id
theorem nlt_intro (n m : Nat) : nle (Nat.succ n) m → nlt n m := id

theorem npow_zero (n : Nat) : npow n Nat.zero = Nat.succ Nat.zero := rfl
theorem npow_succ (n m : Nat) : npow n (Nat.succ m) = nmul (npow n m) n := rfl

theorem nmin_left (n m : Nat) : nle n m → nmin n m = n := Nat.min_eq_left
theorem nmin_right (n m : Nat) : nle m n → nmin n m = m := Nat.min_eq_right

theorem nmax_left (n m : Nat) : nle m n → nmax n m = n := Nat.max_eq_left
theorem nmax_right (n m : Nat) : nle n m → nmax n m = m := Nat.max_eq_right

end Port

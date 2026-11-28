/-
Theorems of `Init.Data.Nat.Basic` whose proofs use type classes that are structures in `Prop`,
and `funext`. The implementations of those structures are generated (`ImplGen.lean`).

  LEAN_PATH=. lean NatLib5.lean      (writes ../export/natlib5.sexp)
-/
import ImplGen

def nle (n m : Nat) : Prop := n ≤ m
def nlt (n m : Nat) : Prop := n < m
def nadd (n m : Nat) : Nat := n + m
def nsub (n m : Nat) : Nat := n - m

theorem nlt_def (n m : Nat) : nlt n m → nle (Nat.succ n) m := id
theorem nlt_intro (n m : Nat) : nle (Nat.succ n) m → nlt n m := id
theorem nle_refl (n : Nat) : nle n n := Nat.le_refl n
theorem nle_step (n m : Nat) : nle n m → nle n (Nat.succ m) := Nat.le_succ_of_le
theorem nle_zero (n : Nat) : nle n Nat.zero → n = Nat.zero := Nat.eq_zero_of_le_zero
theorem nle_succ (n m : Nat) : nle n (Nat.succ m) → nle n m ∨ n = Nat.succ m :=
  Nat.le_or_eq_of_le_succ
theorem nadd_zero (n : Nat) : nadd n Nat.zero = n := rfl
theorem nadd_succ (n m : Nat) : nadd n (Nat.succ m) = Nat.succ (nadd n m) := rfl

theorem nlt_irrefl (n : Nat) : nlt n n → False := Nat.lt_irrefl n
theorem nlt_trans (n m k : Nat) : nlt n m → nlt m k → nlt n k := Nat.lt_trans
theorem nle_of_lt (n m : Nat) : nlt n m → nle n m := Nat.le_of_lt
theorem nlt_or_ge (n m : Nat) : nlt n m ∨ nle m n := Nat.lt_or_ge n m
theorem nadd_le_add (a b c d : Nat) : nle a b → nle c d → nle (nadd a c) (nadd b d) :=
  Nat.add_le_add
theorem nle_antisymm_iff (a b : Nat) : a = b ↔ nle a b ∧ nle b a := Nat.le_antisymm_iff
theorem nforall_congr (p q : Nat → Prop) (h : ∀ a, p a = q a) : (∀ a, p a) = (∀ a, q a) :=
  forall_congr h

#port_dump "../export/natlib5.sexp" nlt_def nlt_intro nle_refl nle_step nle_zero nle_succ
  nadd_zero nadd_succ nlt_irrefl nlt_trans nle_of_lt nlt_or_ge nadd_le_add nle_antisymm_iff
  nforall_congr

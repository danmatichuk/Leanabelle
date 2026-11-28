/-
Theorems of Lean's `Nat` library whose proofs use `True`, `Iff` and the axiom `propext`.

`True` and `Iff` are inductive types. On the Isabelle side they are not modelled as such: the
definitions in the namespace `Impl` implement their constants, and the checker there verifies
each implementation against the type that Lean gives to the constant.

  LEAN_PATH=. lean NatLib2.lean      (writes ../export/natlib2.sexp)
-/
import Dump
open Lean Elab Command

set_option linter.defProp false

namespace Impl

def True : Prop := ∀ p : Prop, p → p
def True.intro : Impl.True := fun _ h => h

def Iff (a b : Prop) : Prop := ∀ p : Prop, ((a → b) → (b → a) → p) → p
def Iff.intro {a b : Prop} (mp : a → b) (mpr : b → a) : Impl.Iff a b := fun _ k => k mp mpr

end Impl

def nadd (n m : Nat) : Nat := n + m
def nmul (n m : Nat) : Nat := n * m
def nsub (n m : Nat) : Nat := n - m
def npred (n : Nat) : Nat := Nat.pred n

theorem nadd_zero (n : Nat) : nadd n Nat.zero = n := rfl
theorem nadd_succ (n m : Nat) : nadd n (Nat.succ m) = Nat.succ (nadd n m) := rfl
theorem nmul_zero (n : Nat) : nmul n Nat.zero = Nat.zero := rfl
theorem nmul_succ (n m : Nat) : nmul n (Nat.succ m) = nadd (nmul n m) n := rfl
theorem npred_zero : npred Nat.zero = Nat.zero := rfl
theorem npred_succ (n : Nat) : npred (Nat.succ n) = n := rfl
theorem nsub_zero (n : Nat) : nsub n Nat.zero = n := rfl
theorem nsub_succ (n m : Nat) : nsub n (Nat.succ m) = npred (nsub n m) := rfl

theorem nmul_assoc (n m k : Nat) : nmul (nmul n m) k = nmul n (nmul m k) := Nat.mul_assoc n m k
theorem nadd_sub_cancel (n m : Nat) : nsub (nadd n m) m = n := @Nat.add_sub_cancel n m

elab "#dump_natlib2" : command => do
  dumpTo (← getEnv) "../export/natlib2.sexp"
    [``Impl.True, ``Impl.True.intro, ``Impl.Iff, ``Impl.Iff.intro,
     ``nadd_zero, ``nadd_succ, ``nmul_zero, ``nmul_succ, ``npred_zero, ``npred_succ,
     ``nsub_zero, ``nsub_succ, ``nmul_assoc, ``nadd_sub_cancel]

#dump_natlib2

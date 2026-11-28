/-
Several theorems of Lean's `Nat` library, to carry over to Isabelle/HOL. The operations are
wrapped in constants of type `Nat → Nat → Nat` with their defining equations, so that nothing in
the statements mentions type classes or literals.

  LEAN_PATH=. lean NatLib.lean       (writes ../export/natlib.sexp)
-/
import Dump
open Lean Elab Command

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

theorem nadd_comm (n m : Nat) : nadd n m = nadd m n := Nat.add_comm n m
theorem nadd_assoc (n m k : Nat) : nadd (nadd n m) k = nadd n (nadd m k) := Nat.add_assoc n m k
theorem nmul_comm (n m : Nat) : nmul n m = nmul m n := Nat.mul_comm n m
theorem nleft_distrib (n m k : Nat) : nmul n (nadd m k) = nadd (nmul n m) (nmul n k) :=
  Nat.left_distrib n m k
theorem nsub_self (n : Nat) : nsub n n = Nat.zero := Nat.sub_self n

elab "#dump_natlib" : command => do
  dumpTo (← getEnv) "../export/natlib.sexp"
    [``nadd_zero, ``nadd_succ, ``nmul_zero, ``nmul_succ, ``npred_zero, ``npred_succ,
     ``nsub_zero, ``nsub_succ,
     ``nadd_comm, ``nadd_assoc, ``nmul_comm, ``nleft_distrib, ``nsub_self]

#dump_natlib

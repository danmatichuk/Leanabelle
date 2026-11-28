/-
`Nat.add_comm` of Lean's library, to carry over to Isabelle/HOL. The statement is put in terms of
a constant `nadd` of type `Nat → Nat → Nat`, with its two equations, so that nothing in the
statements mentions type classes.

  LEAN_PATH=. lean Cone.lean         (writes ../export/addcomm.sexp)
-/
import Dump
open Lean Elab Command

def nadd (n m : Nat) : Nat := n + m

theorem nadd_zero (n : Nat) : nadd n Nat.zero = n := rfl

theorem nadd_succ (n m : Nat) : nadd n (Nat.succ m) = Nat.succ (nadd n m) := rfl

theorem nadd_comm (n m : Nat) : nadd n m = nadd m n := Nat.add_comm n m

elab "#dump_cone" : command => do
  dumpTo (← getEnv) "../export/addcomm.sexp" [``nadd_zero, ``nadd_succ, ``nadd_comm]

#dump_cone

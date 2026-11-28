/-
A result to carry over to Isabelle/HOL: commutativity of an addition defined with `Nat.rec`.
It is stated and proved with `Nat` and `Eq` only (no type classes, no literals), which is what
the first version of the model covers.

  lean -o Dump.olean Dump.lean
  LEAN_PATH=. lean Port.lean         (writes ../export/port.sexp)
-/
import Dump
open Lean Elab Command

noncomputable def myadd (n m : Nat) : Nat := Nat.rec n (fun _ r => Nat.succ r) m

theorem zero_myadd (n : Nat) : myadd Nat.zero n = n :=
  Nat.rec (motive := fun n => myadd Nat.zero n = n) rfl (fun _ ih => congrArg Nat.succ ih) n

theorem succ_myadd (n m : Nat) : myadd (Nat.succ n) m = Nat.succ (myadd n m) :=
  Nat.rec (motive := fun m => myadd (Nat.succ n) m = Nat.succ (myadd n m)) rfl
    (fun _ ih => congrArg Nat.succ ih) m

theorem myadd_comm (n m : Nat) : myadd n m = myadd m n :=
  Nat.rec (motive := fun m => myadd n m = myadd m n) (Eq.symm (zero_myadd n))
    (fun m ih => Eq.trans (congrArg Nat.succ ih) (Eq.symm (succ_myadd m n))) m

elab "#dump_port" : command => do
  dumpTo (← getEnv) "../export/port.sexp" [``myadd_comm]

#dump_port

/-
Which declarations a few theorems of Lean's `Nat` library depend on.

  LEAN_PATH=. lean Survey.lean       (writes ../export/survey/*.sexp)
-/
import Dump
open Lean Elab Command

elab "#dump_survey" : command => do
  let env ← getEnv
  dumpTo env "../export/survey/add_assoc.sexp" [``Nat.add_assoc]
  dumpTo env "../export/survey/mul_comm.sexp" [``Nat.mul_comm]
  dumpTo env "../export/survey/left_distrib.sexp" [``Nat.left_distrib]
  dumpTo env "../export/survey/mul_assoc.sexp" [``Nat.mul_assoc]
  dumpTo env "../export/survey/le_refl.sexp" [``Nat.le_refl]
  dumpTo env "../export/survey/le_trans.sexp" [``Nat.le_trans]
  dumpTo env "../export/survey/sub_self.sexp" [``Nat.sub_self]
  dumpTo env "../export/survey/add_sub_cancel.sexp" [``Nat.add_sub_cancel]
  dumpTo env "../export/survey/succ_ne_zero.sexp" [``Nat.succ_ne_zero]

#dump_survey

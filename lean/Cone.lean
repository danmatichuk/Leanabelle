/-
The declarations that `Nat.add_comm` depends on, to see what the model has to cover.

  LEAN_PATH=. lean Cone.lean         (writes ../export/addcomm.sexp)
-/
import Dump
open Lean Elab Command

elab "#dump_cone" : command => do
  dumpTo (← getEnv) "../export/addcomm.sexp" [``Nat.add_comm]

#dump_cone

/-
`Nat.succ_ne_zero` of Lean's library. Its proof uses `False`, `Bool` and their recursors, which
are implemented in `Impl.lean`.

  LEAN_PATH=. lean NatLib3.lean      (writes ../export/natlib3.sexp)
-/
import Dump
import Impl
open Lean Elab Command

theorem nsucc_ne_zero (n : Nat) : Nat.succ n = Nat.zero → False := Nat.succ_ne_zero n

elab "#dump_natlib3" : command => do
  dumpTo (← getEnv) "../export/natlib3.sexp" (implRoots ++ [``nsucc_ne_zero])

#dump_natlib3

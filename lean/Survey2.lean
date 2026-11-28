/-
A broad test: the first theorems of `Init.Data.Nat.Basic` (in alphabetical order) with everything
they depend on, to see what the Isabelle side accepts.

  LEAN_PATH=. lean Survey2.lean      (writes ../export/survey2.sexp)
-/
import Dump
import ImplGen
open Lean Elab Command

elab "#dump_survey2" : command => do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Init.Data.Nat.Basic | throwError "module not found"
  let names := env.constants.fold (init := #[]) fun acc n ci =>
    if env.getModuleIdxFor? n == some modIdx && !n.isInternal &&
        (match ci with | .thmInfo _ => true | _ => false)
    then acc.push n else acc
  let names := (names.qsort (fun a b => a.toString < b.toString)).toList.take 150
  logInfo m!"{names.length} theorems, from {names.head!} to {names.getLast!}"
  let all ← liftTermElabM <| ImplGen.prepare names
  dumpTo (← getEnv) "../export/survey2.sexp" all

#dump_survey2

/-
The declarations of the quotient constants, the axiom `Quot.sound`, and the equation for
`Quot.lift`, as the Isabelle side takes them into its model (`Port/CIC_Quot_Port.thy` reads
this file).

  LEAN_PATH=. lean QuotDump.lean      (writes ../export/quot.sexp)
-/
import Dump
import Impl
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Quot.sound, ``ImplAux.Iota.Quot.mk]
  let only := names.foldl (·.insert ·) ({} : NameSet)
  discard <| dumpToSet env "../export/quot.sexp" names [] (some only)

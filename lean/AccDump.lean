/-
The declarations of `Acc`, and the equation for its recursor, as the Isabelle side takes them
into its model (`Port/CIC_Acc_Port.thy` reads this file).

  LEAN_PATH=. lean AccDump.lean      (writes ../export/acc.sexp)
-/
import ImplGen
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := [``Acc, ``Acc.intro, ``Acc.rec, ``ImplAux.Iota.Acc.intro]
  let only := names.foldl (·.insert ·) ({} : NameSet)
  discard <| dumpToSet env "../export/acc.sexp" names [] (some only)

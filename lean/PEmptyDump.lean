/-
The declarations of `PEmpty` and its recursor, as the Isabelle side takes them into its model
(`Port/CIC_PEmpty_Port.thy` reads this file).

  LEAN_PATH=. lean PEmptyDump.lean      (writes ../export/pempty.sexp)
-/
import ImplGen
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := [``PEmpty, ``PEmpty.rec]
  let only := names.foldl (·.insert ·) ({} : NameSet)
  discard <| dumpToSet env "../export/pempty.sexp" names [] (some only)

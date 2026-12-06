import Lean

/-! Shared helpers for the files in `reproofs/`: kernel timing and term size of declarations, and
the tactics `extract` / `extract_as` that prove a goal as a separate auxiliary theorem. -/

namespace SplitTools

open Lean in
/-- Number of distinct subterms of `e` (its size as a DAG). -/
partial def dagSize (e : Expr) : Nat :=
  let rec go (e : Expr) : StateM (Std.HashSet Expr) Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()
  ((go e).run {}).2.size

open Lean Elab Command Meta Tactic in
/-- The time Lean's kernel takes to check the value of a declaration again. -/
def ktime (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? n | logInfo m!"{n}: not found"
  let some v := ci.value? (allowOpaque := true) | logInfo m!"{n}: no value"
  let t0 ← IO.monoMsNow
  let r := Lean.Kernel.check env {} v
  let ok := match r with | .ok _ => true | .error _ => false
  let t1 ← IO.monoMsNow
  logInfo m!"{n}: {t1 - t0} ms, ok = {ok}, value: {dagSize v} distinct subterms \
    ({v.getUsedConstants.size} constants), statement: {dagSize ci.type} distinct subterms"

open Lean Elab Command in
/-- Kernel time of every declaration of this file whose name starts with `pre`. -/
def ktimeAll (pre : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut ns : Array Name := #[]
  for (n, _) in env.constants.map₂.toList do
    if pre.isPrefixOf n then ns := ns.push n
  for n in ns.qsort (·.toString < ·.toString) do ktime n

open Lean Elab Tactic Meta in
/-- `extract tac`: prove the main goal with `tac` in a separate auxiliary theorem
(`<decl>._part_<i>`) whose statement is the goal, closed over the local context it uses. -/
elab "extract " tac:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then
      logInfo m!"extract: goal has metavariables, proved inline"
      evalTactic tac
      return
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← Tactic.run m.mvarId! do
      evalTactic tac
      Term.synthesizeSyntheticMVarsNoPostponing
    unless gs.isEmpty do throwError "extract: unsolved goals {goalsToMessageData gs}"
    let v ← instantiateMVars m
    if v.hasExprMVar then throwError "extract: proof still has metavariables"
    let e ← mkAuxTheorem ty v (zetaDelta := true) (kind? := `_part) (cache := false)
    g.assign e
    replaceMainGoal []

open Lean Elab Tactic Meta in
/-- `extract_as nm tac`: like `extract`, but the auxiliary theorem is `<declaration>.nm`. -/
elab "extract_as " nm:ident tac:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then
      logInfo m!"extract_as {nm.getId}: goal has metavariables, proved inline"
      evalTactic tac
      return
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← Tactic.run m.mvarId! do
      evalTactic tac
      Term.synthesizeSyntheticMVarsNoPostponing
    unless gs.isEmpty do throwError "extract_as: unsolved goals {goalsToMessageData gs}"
    let v ← instantiateMVars m
    if v.hasExprMVar then throwError "extract_as: proof still has metavariables"
    let r ← Closure.mkValueTypeClosure ty v (zetaDelta := true)
    let some decl ← Term.getDeclName? | throwError "extract_as: no declaration name"
    let name := decl ++ nm.getId
    addDecl <| .thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
    g.assign (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)
    replaceMainGoal []

open Lean Elab Tactic Meta in
/-- `extract_as' nm tac`: like `extract_as`, but also when the goal still contains metavariables
(they become parameters of the auxiliary theorem). This is the behaviour the first versions of the
files had; it is kept for the parts that were certified that way. -/
elab "extract_as' " nm:ident tac:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← Tactic.run m.mvarId! do
      evalTactic tac
      Term.synthesizeSyntheticMVarsNoPostponing
    unless gs.isEmpty do throwError "extract_as': unsolved goals {goalsToMessageData gs}"
    let v ← instantiateMVars m
    if v.hasExprMVar then throwError "extract_as': proof still has metavariables"
    let r ← Closure.mkValueTypeClosure ty v (zetaDelta := true)
    let some decl ← Term.getDeclName? | throwError "extract_as': no declaration name"
    let name := decl ++ nm.getId
    addDecl <| .thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
    g.assign (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)
    replaceMainGoal []

end SplitTools

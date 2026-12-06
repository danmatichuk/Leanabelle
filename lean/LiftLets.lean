/-
The `let`s of a proof lifted into declarations of their own:

  #lift_lets c n

adds `Lifted.c` with the type of `c` and its value in which every `let x := v; b` (a `have` is
one) whose value `v` has at least `n` nodes is replaced: `v` becomes a constant `Lifted.c._lift_i`,
a definition, or a theorem if `v` is a proof, closed over the variables it mentions, and `b` is
taken with that constant applied to them in place of `x`. The values are lifted from the inside
out, so that a later value mentions the constants of the earlier ones and not their values.

A value under a `let` is checked wherever the checker of `CIC_Port` meets it again (it replaces the
variable by the value at once); as a constant it is checked once. `Lifted.c` can then stand for
the proof of `c` in an export (`readReplacements`, `ConeExport.lean`): the statement is that of
`c`, and what is checked is `Lifted.c` and that it has that statement.

  LEAN_PATH=. lean -o LiftLets.olean LiftLets.lean
-/
import Lean
open Lean Meta Elab Command

namespace LiftLets

/-- The number of nodes of the term as a tree, counted up to `cap`. -/
partial def sizeUpTo (cap : Nat) (e : Expr) : Nat := go e 0
where
  go (e : Expr) (n : Nat) : Nat :=
    if n > cap then n else
    match e with
    | .app f a => go a (go f (n + 1))
    | .lam _ t b _ => go b (go t (n + 1))
    | .forallE _ t b _ => go b (go t (n + 1))
    | .letE _ t v b _ => go b (go v (go t (n + 1)))
    | .mdata _ e => go e n
    | .proj _ _ e => go e (n + 1)
    | _ => n + 1

structure St where
  next : Nat := 1
  aux : Array Name := #[]

/-- `e` with its large `let` values as constants `pre._lift_i`. -/
partial def lift (pre : Name) (minSize : Nat) (e : Expr) : StateRefT St MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match e with
    | .letE _ ty v b _ =>
      if sizeUpTo minSize v < minSize then return .continue
      -- the value first: its own `let`s
      let v ← lift pre minSize v
      let ty ← lift pre minSize ty
      let isProof ← Meta.isProp ty
      let i := (← get).next
      let name := pre ++ (`_lift).appendIndexAfter i
      modify fun s => { s with next := i + 1, aux := s.aux.push name }
      let r ← Closure.mkValueTypeClosure ty v (zetaDelta := false)
      let decl : Declaration :=
        if isProof then
          .thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
        else
          .defnDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value,
                      hints := .abbrev, safety := .safe }
      addDecl decl
      let c := mkAppN (mkConst name r.levelArgs.toList) r.exprArgs
      return .visit (b.instantiate1 c)
    | _ => return .continue)

end LiftLets

/-- `#lift_lets c n`: `Lifted.c`, the value of `c` with its `let`s of `n` nodes or more lifted. -/
elab "#lift_lets " id:ident n:num : command => liftTermElabM do
  let decl ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo decl
  let some v := ci.value? (allowOpaque := true) | throwError "{decl} has no value"
  let new := `Lifted ++ decl
  let (v', st) ← (LiftLets.lift new n.getNat v).run {}
  let d : Declaration :=
    match ci with
    | .thmInfo _ => .thmDecl { name := new, levelParams := ci.levelParams, type := ci.type, value := v' }
    | _ => .defnDecl { name := new, levelParams := ci.levelParams, type := ci.type, value := v',
                       hints := .abbrev, safety := .safe }
  addDecl d
  logInfo m!"{decl}: {st.aux.size} values lifted; value {LiftLets.sizeUpTo 100000000 v} -> {LiftLets.sizeUpTo 100000000 v'} nodes as a tree"

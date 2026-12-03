/-
Generating implementations (see `Impl.lean`) and exporting.

`#port_dump "file" c₁ c₂ …` writes the constants `cᵢ` with everything they depend on, together
with the implementations.

A theorem among the `cᵢ` whose statement uses the operations of `Nat` through type classes
(`n + m`, `n ≤ m`, `n ^ m`, `min`, `max`, `∣`, numerals, also `¬` and `≠`) is restated with the plain constants of `Ops.lean`,
as a theorem `Port.cᵢ` proved by `cᵢ`; the theorems that determine those constants are written
too.

Before writing, it generates the implementations that follow a fixed recipe and are not there
yet:

* for a structure in `Prop` whose fields are all proofs: the type as the impredicative encoding
  of its constructor, the constructor, the projection functions, `rec` and `casesOn`. The
  projections of a proof are proofs, so everything that has to hold by computation holds by proof
  irrelevance.

* for a structure that is not in `Prop`: `rec`, by the primitive projections (`casesOn`, `recOn`
  and `noConfusion` are defined from it).

* for an inductive type that is not a proposition, has no indices and no recursion, and has
  several constructors or none: the type as the dependent pairs `⟨n, x⟩` of a number `n` and,
  for `n` the number of a constructor, the fields `x` of that constructor (as nested pairs,
  lifted to the universe of the type; for a number that is not one of a constructor there is
  no `x`). The constructors; and `rec`, by `Nat.rec` on `n`, as often as there are
  constructors. `rec` at a constructor computes to the minor premise by the computation of
  `Nat.rec` and of projections; that `rec` has its type needs eta for the pairs.

* for an inductive type like `List`: not a proposition, no indices, and recursive only in that a
  constructor may have one argument of the type itself. The type as the pairs `⟨n, v⟩` of a
  depth `n` and a value `v` of the type `V n`, where `V` is defined by `Nat.rec`: `V 0` is the
  sum (as above) of the constructors without a recursive argument, and `V (n + 1)` the sum of
  the others, with `V n` in place of the recursive argument. A list is its length with the
  tuple of its elements. `rec` is `Nat.rec` on the depth, and then as for a sum.

* for the other recursive types, indexed families, mutual groups and nested types, like
  `Lean.ParserDescr`, `Std.Format`, `Lean.Name` and `Lean.Syntax` (`implFamily`): not
  propositions, in `Type u`, the recursive fields of types of the group or of its auxiliary
  types, the nested occurrences (`Array Syntax`, `List Syntax`), not under binders: the trees of
  `ImplAux.Rose` (`ImplRose.lean`, trees by their height, one encoding for each) whose nodes are
  the constructors, of the auxiliary types too, labelled with their number and other fields,
  with the recursive fields as children, and with a signature (which type of the group, at
  which indices); a type at its indices is the subtype of the trees in which every node has
  the children its constructor gives it and whose root has that signature
  (`ImplAux.Rose.Fam`). `rec` by `ImplAux.Rose.recI`, which takes the list of children apart by
  its length; its equations hold by `ImplAux.Rose.recI_node`. A field of an auxiliary type is a
  value of that type (an array), encoded as a tree for the node; the recursors decode it again
  and carry their results along the proofs that this gives the value back. Not `List`, on which
  the trees are built: it is implemented as above.

* for an inductive predicate that eliminates into `Prop` only (no mutual or nested recursion):
  the type as its impredicative encoding, the least predicate closed under the constructors;
  the constructors; and `rec`, which goes through the encoded pair of a proof and the motive at
  it. Again everything that has to hold by computation holds by proof irrelevance.

  lean -o ImplGen.olean ImplGen.lean
-/
import Dump
import Impl
import ImplRose
import Ops
open Lean Meta Elab Command

namespace ImplGen

def implName (n : Name) : Name := `Impl ++ n

/-- Refer to the implementations of the constants in `s`. -/
def toImpl (s : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if s.contains n then some (.const (implName n) ls) else none
    | _ => none

/-- The constants that the given ones depend on, through types, values, constructors. -/
partial def cone (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if let .inductInfo iv := ci then used := used ++ iv.ctors.toArray
    todo := used.toList ++ todo
  return seen

def addDef (name : Name) (levelParams : List Name) (type value : Expr) : MetaM Unit := do
  addDecl <| .defnDecl
    { name, levelParams, type, value, hints := .abbrev, safety := .safe }

/-- Is `S` a structure in `Prop` all of whose fields are proofs? -/
def isPropStructure (S : Name) : MetaM Bool := do
  let env ← getEnv
  if (getStructureInfo? env S).isNone then return false
  let .inductInfo ind ← getConstInfo S | return false
  if ind.numIndices != 0 || ind.isRec || ind.ctors.length != 1 then return false
  let ctor ← getConstInfo ind.ctors.head!
  forallTelescope ind.type fun ps r => do
    if !r.isProp then return false
    forallTelescope (← instantiateForall ctor.type ps) fun fs _ =>
      fs.allM fun f => do isProp (← inferType f)

/-- The implementation of a structure in `Prop`. -/
def implPropStructure (S : Name) : MetaM Unit := do
  let env ← getEnv
  let some info := getStructureInfo? env S | throwError "not a structure: {S}"
  let .inductInfo ind ← getConstInfo S | throwError "not an inductive type: {S}"
  let ctorName := ind.ctors.head!
  let .ctorInfo ctor ← getConstInfo ctorName | throwError "not a constructor: {ctorName}"
  let numFields := ctor.numFields
  let lvls := ind.levelParams
  let us := lvls.map mkLevelParam
  let projs := info.fieldNames.filterMap fun f => getProjFnForField? env S f
  let recName := mkRecName S
  let casesName := mkCasesOnName S
  let names : NameSet :=
    (projs.foldl (·.insert ·) ({} : NameSet)) |>.insert S |>.insert ctorName
  let imp := toImpl names
  -- the type: `fun ps => ∀ p : Prop, (fields → p) → p`
  let tyVal ← forallTelescope ind.type fun ps _ => do
    let ctorTy ← instantiateForall ctor.type ps
    let body ← withLocalDeclD `p (mkSort Level.zero) fun p => do
      let k ← forallTelescope ctorTy fun fs _ => mkForallFVars fs p
      mkForallFVars #[p] (← mkArrow k p)
    mkLambdaFVars ps body
  addDef (implName S) lvls ind.type tyVal
  -- the constructor: `fun ps fs p k => k fs`
  let mkVal ← forallBoundedTelescope (imp ctor.type) (some (ind.numParams + numFields)) fun xs _ => do
    let ps := xs.extract 0 ind.numParams
    let fs := xs.extract ind.numParams xs.size
    let ctorTy ← instantiateForall ctor.type ps
    withLocalDeclD `p (mkSort Level.zero) fun p => do
      let kTy ← forallTelescope ctorTy fun fs' _ => mkForallFVars fs' p
      withLocalDeclD `k kTy fun k =>
        mkLambdaFVars (xs ++ #[p, k]) (mkAppN k fs)
  addDef (implName ctorName) lvls (imp ctor.type) mkVal
  -- the projections: `fun ps self => self _ (fun fs => fsᵢ)`
  for i in [0:projs.size] do
    let P := projs[i]!
    let pi ← getConstInfo P
    let pTy := imp pi.type
    let pVal ← forallBoundedTelescope pTy (some (ind.numParams + 1)) fun xs r => do
      let ps := xs.extract 0 ind.numParams
      let self := xs[ind.numParams]!
      let ctorTy ← instantiateForall ctor.type ps
      let k ← forallTelescope ctorTy fun fs' _ => mkLambdaFVars fs' fs'[i]!
      mkLambdaFVars xs (mkAppN self #[r, k])
    addDef (implName P) pi.levelParams pTy pVal
  -- `rec` and `casesOn`: the minor premise at the projections
  let imp' := toImpl (names.insert recName |>.insert casesName)
  let elim (name : Name) (minorFirst : Bool) : MetaM Unit := do
    let ci ← getConstInfo name
    let ty := imp' ci.type
    let val ← forallBoundedTelescope ty (some (ind.numParams + 3)) fun xs _ => do
      let ps := xs.extract 0 ind.numParams
      let (mk, t) :=
        if minorFirst then (xs[ind.numParams + 1]!, xs[ind.numParams + 2]!)
        else (xs[ind.numParams + 2]!, xs[ind.numParams + 1]!)
      let args := projs.map fun P => mkAppN (.const (implName P) us) (ps.push t)
      mkLambdaFVars xs (mkAppN mk args)
    addDef (implName name) ci.levelParams ty val
  elim recName true
  if (← getEnv).contains casesName then elim casesName false

/-- Is `S` a proposition with one constructor, all of whose fields are proofs, that is not
    declared as a structure (like `WellFounded`)? It eliminates into every sort. -/
def isPropSingle (S : Name) : MetaM Bool := do
  let env ← getEnv
  if (getStructureInfo? env S).isSome then return false
  let .inductInfo ind ← getConstInfo S | return false
  if ind.numIndices != 0 || ind.isRec || ind.ctors.length != 1 then return false
  let ctor ← getConstInfo ind.ctors.head!
  forallTelescope ind.type fun ps r => do
    if !r.isProp then return false
    forallTelescope (← instantiateForall ctor.type ps) fun fs _ =>
      fs.allM fun f => do isProp (← inferType f)

/-- Its implementation, as for a structure in `Prop`, but without projection functions: the
    fields of a proof `t` are `t _ (fun fs => fsᵢ)`. -/
def implPropSingle (S : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo S | throwError "not an inductive type: {S}"
  let ctorName := ind.ctors.head!
  let .ctorInfo ctor ← getConstInfo ctorName | throwError "not a constructor: {ctorName}"
  let numFields := ctor.numFields
  let lvls := ind.levelParams
  let recName := mkRecName S
  let casesName := mkCasesOnName S
  let names : NameSet := (({} : NameSet).insert S).insert ctorName
  let imp := toImpl names
  -- the type: `fun ps => ∀ p : Prop, (fields → p) → p`
  let tyVal ← forallTelescope ind.type fun ps _ => do
    let ctorTy ← instantiateForall ctor.type ps
    let body ← withLocalDeclD `p (mkSort Level.zero) fun p => do
      let k ← forallTelescope ctorTy fun fs _ => mkForallFVars fs p
      mkForallFVars #[p] (← mkArrow k p)
    mkLambdaFVars ps body
  addDef (implName S) lvls ind.type tyVal
  -- the constructor: `fun ps fs p k => k fs`
  let mkVal ← forallBoundedTelescope (imp ctor.type) (some (ind.numParams + numFields)) fun xs _ => do
    let ps := xs.extract 0 ind.numParams
    let fs := xs.extract ind.numParams xs.size
    let ctorTy ← instantiateForall ctor.type ps
    withLocalDeclD `p (mkSort Level.zero) fun p => do
      let kTy ← forallTelescope ctorTy fun fs' _ => mkForallFVars fs' p
      withLocalDeclD `k kTy fun k =>
        mkLambdaFVars (xs ++ #[p, k]) (mkAppN k fs)
  addDef (implName ctorName) lvls (imp ctor.type) mkVal
  -- `rec` and `casesOn`: the minor premise at the fields of the proof
  let imp' := toImpl (names.insert recName |>.insert casesName)
  let elim (name : Name) (minorFirst : Bool) : MetaM Unit := do
    let ci ← getConstInfo name
    let ty := imp' ci.type
    let val ← forallBoundedTelescope ty (some (ind.numParams + 3)) fun xs _ => do
      let ps := xs.extract 0 ind.numParams
      let (mk, t) :=
        if minorFirst then (xs[ind.numParams + 1]!, xs[ind.numParams + 2]!)
        else (xs[ind.numParams + 2]!, xs[ind.numParams + 1]!)
      let ctorTy ← instantiateForall ctor.type ps
      let args ← forallTelescope ctorTy fun fs _ => do
        let mut projs : Array Expr := #[]
        for i in [0:fs.size] do
          let A := (← inferType fs[i]!).replaceFVars (fs.extract 0 i) projs
          let k ← mkLambdaFVars fs fs[i]!
          projs := projs.push (mkAppN t #[A, k])
        return projs
      mkLambdaFVars xs (mkAppN mk args)
    addDef (implName name) ci.levelParams ty val
  elim recName true
  if (← getEnv).contains casesName then elim casesName false

/-! Structures that are not in `Prop` -/

/-- Is `S` an inductive type with one constructor, no indices and no recursion, not in `Prop`?
    Such a type is modelled as a structure, with primitive projections. -/
def isPlainStructure (S : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo S | return false
  if ind.numIndices != 0 || ind.isRec || ind.ctors.length != 1 then return false
  forallTelescope ind.type fun _ r => return !r.isProp

/-- The recursor of such a structure: the minor premise at the projections. That it has the
    type of the recursor is structure eta. -/
def implStructRec (S : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo S | throwError "not an inductive type: {S}"
  let .ctorInfo ctor ← getConstInfo ind.ctors.head! | throwError "not a constructor"
  let rc ← getConstInfo (mkRecName S)
  let val ← forallBoundedTelescope rc.type (some (ind.numParams + 3)) fun xs _ => do
    let mk := xs[ind.numParams + 1]!
    let t := xs[ind.numParams + 2]!
    let args := (Array.range ctor.numFields).map fun i => Expr.proj S i t
    mkLambdaFVars xs (mkAppN mk args)
  addDef (implName (mkRecName S)) rc.levelParams rc.type val

/-! How recursors compute -/

def iotaName (ctor : Name) : Name := `ImplAux.Iota ++ ctor

/-- For every constructor `c` of `I` the theorem `ImplAux.Iota.c`: the recursor at `c` is the
    minor premise, with the recursor at the recursive arguments. It holds by computation. The
    binders are those of the recursor up to the minor premises, then the fields of `c`: the
    Isabelle side checks the arguments of a recursor against them when it rewrites with the
    equation (`s_rule`). -/
def implIotaEqs (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let nc := ind.ctors.length
  let rc ← getConstInfo (mkRecName I)
  let us := rc.levelParams.map mkLevelParam
  let cus := ind.levelParams.map mkLevelParam
  for j in [0:nc] do
    let c := ind.ctors[j]!
    let ci ← getConstInfo c
    let (type, value) ← forallBoundedTelescope rc.type (some (np + 1 + nc)) fun pre _ => do
      let ps := pre.extract 0 np
      let mins := pre.extract (np + 1) (np + 1 + nc)
      forallTelescope (← instantiateForall ci.type ps) fun fs _ => do
        let recAt (t : Expr) := mkAppN (.const rc.name us) (pre.push t)
        -- a recursive field `f : ∀ ys, I ps` (a function for a type that branches over a type,
        -- like `WType`): the recursor at it, `fun ys => rec (f ys)`
        let mut ihs := #[]
        for f in fs do
          let ih? ← forallTelescope (← inferType f) fun ys b => do
            if b.getAppFn.isConstOf I then
              return some (← mkLambdaFVars ys (recAt (mkAppN f ys)))
            else return none
          if let some ih := ih? then ihs := ihs.push ih
        let lhs := recAt (mkAppN (.const c cus) (ps ++ fs))
        let rhs := mkAppN mins[j]! (fs ++ ihs)
        let type ← mkForallFVars (pre ++ fs) (← mkEq lhs rhs)
        let value ← mkLambdaFVars (pre ++ fs) (← mkEqRefl lhs)
        return (type, value)
    addDecl <| .thmDecl { name := iotaName c, levelParams := rc.levelParams, type, value }

/-- Inductive types that the Isabelle side has in its model as they are, not implemented: only
    the equations of their recursors are generated (for `Acc` the equation is in `Impl.lean`,
    which has no Mathlib). `WType` is in `Model/CIC_W.thy`. -/
def primitives : List Name := [`WType]

/-- The equations of a primitive type, unless they are there. -/
def primitiveEqs (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let env ← getEnv
  unless ind.ctors.all fun c => env.contains (iotaName c) do
    implIotaEqs I

/-! Types with several constructors -/

/-- Is `I` an inductive type that is not a proposition, with several constructors or none, no
    indices and no recursion? -/
def isSumType (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.numIndices != 0 || ind.isRec || ind.ctors.length == 1 || ind.all.length != 1
      || ind.isUnsafe then
    return false
  -- the pairs are in `Sort (max 1 s)`: not for `PEmpty : Sort u`
  forallTelescope ind.type fun _ r => return r.isSort && r.sortLevel!.isNeverZero

def succs : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => mkApp (mkConst ``Nat.succ) (succs k e)

/-- The fields `fs` of a constructor as one type: `True` if there are none, the type of the
    only one, or nested dependent pairs. -/
partial def tupleTy (fs : Array Expr) (i : Nat := 0) : MetaM Expr := do
  if fs.size == 0 then return mkConst ``True
  if i + 1 == fs.size then inferType fs[i]!
  else
    let rest ← tupleTy fs (i + 1)
    mkAppM ``ImplAux.DPair #[← mkLambdaFVars #[fs[i]!] rest]

partial def tupleVal (fs : Array Expr) (i : Nat := 0) : MetaM Expr := do
  if fs.size == 0 then return mkConst ``True.intro
  if i + 1 == fs.size then return fs[i]!
  else
    let β ← mkLambdaFVars #[fs[i]!] (← tupleTy fs (i + 1))
    mkAppOptM ``ImplAux.DPair.mk #[none, some β, some fs[i]!, some (← tupleVal fs (i + 1))]

/-- The `n` fields, from a value of their type. -/
def tupleProjs (n : Nat) (d : Expr) : Array Expr := Id.run do
  if n == 0 then return #[]
  let mut d := d
  let mut out := #[]
  for _ in [0:n - 1] do
    out := out.push (.proj ``ImplAux.DPair 0 d)
    d := .proj ``ImplAux.DPair 1 d
  return out.push d

/-- The implementation of a type with several constructors. -/
def implSumType (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let lvls := ind.levelParams
  let ctors ← ind.ctors.mapM getConstInfo
  let nc := ctors.length
  let recName := mkRecName I
  let names : NameSet := ind.ctors.foldl (·.insert ·) (({} : NameSet).insert I |>.insert recName)
  let imp := toImpl names
  let nat := mkConst ``Nat
  let s ← forallTelescope ind.type fun _ r => return r.sortLevel!
  let junk := mkApp (.const ``PULift [s, Level.zero]) (mkConst ``False)
  -- at given parameters: for every constructor the type of its fields, lifted to the sort of I
  let lifted (ps : Array Expr) : MetaM (Array Expr) :=
    ctors.toArray.mapM fun c => do
      forallTelescope (← instantiateForall c.type ps) fun fs _ => do
        let F ← tupleTy fs
        return mkApp (.const ``PULift [s, ← getLevel F]) F
  -- `sels[j] = fun n => ` the type of what goes with the number `n + j`; `sels[0]` is for the pairs
  let selFns (Ls : Array Expr) : MetaM (Array Expr) := do
    let mut fns := #[mkLambda `n .default nat junk]
    for i in [0:nc] do
      let j := nc - 1 - i
      let next := fns[0]!
      let f ← withLocalDeclD `n nat fun n => do
        let sc ← withLocalDeclD `m nat fun m => withLocalDeclD `ih (mkSort s) fun ih =>
          mkLambdaFVars #[m, ih] (mkApp next m).headBeta
        mkLambdaFVars #[n]
          (mkApp4 (.const ``Nat.rec [Level.succ s]) (mkLambda `n .default nat (mkSort s)) Ls[j]! sc n)
      fns := #[f] ++ fns
    return fns
  let pairC (sel n x : Expr) := mkApp4 (.const ``ImplAux.DPair.mk [Level.one, s]) nat sel n x
  -- the type
  let tyVal ← forallTelescope ind.type fun ps _ => do
    let sels ← selFns (← lifted ps)
    mkLambdaFVars ps (mkApp2 (.const ``ImplAux.DPair [Level.one, s]) nat sels[0]!)
  addDef (implName I) lvls ind.type tyVal
  -- the constructors: `fun ps fs => ⟨j, fs⟩`
  for j in [0:nc] do
    let c := ctors[j]!
    let .ctorInfo cv := c | throwError "not a constructor: {c.name}"
    let ty := imp c.type
    let val ← forallBoundedTelescope ty (some (np + cv.numFields)) fun xs _ => do
      let ps := xs.extract 0 np
      let fs := xs.extract np xs.size
      let Ls ← lifted ps
      let sels ← selFns Ls
      let x := mkApp2 (.const ``PULift.up Ls[j]!.appFn!.constLevels!) Ls[j]!.appArg! (← tupleVal fs)
      mkLambdaFVars xs (pairC sels[0]! (succs j (mkConst ``Nat.zero)) x)
    addDef (implName c.name) c.levelParams ty val
  -- `rec`: by cases on the number, for the pairs with it
  let rc ← getConstInfo recName
  let rty := imp rc.type
  let rval ← forallBoundedTelescope rty (some (np + 1 + nc + 1)) fun xs _ => do
    let ps := xs.extract 0 np
    let motive := xs[np]!
    let mins := xs.extract (np + 1) (np + 1 + nc)
    let t := xs[np + 1 + nc]!
    let Ls ← lifted ps
    let sels ← selFns Ls
    -- `fun n => (x : sels[j] n) → motive ⟨n + j, x⟩`
    let goal (j : Nat) : MetaM Expr := withLocalDeclD `n nat fun n =>
      withLocalDeclD `x (mkApp sels[j]! n).headBeta fun x => do
        mkLambdaFVars #[n] (← mkForallFVars #[x] (mkApp motive (pairC sels[0]! (succs j n) x)))
    let mut r ← withLocalDeclD `n nat fun n => withLocalDeclD `x junk fun x => do
      let mot ← withLocalDeclD `h (mkConst ``False) fun h =>
        mkLambdaFVars #[h] (mkApp motive (pairC sels[0]! (succs nc n) x))
      mkLambdaFVars #[n, x] (← mkAppM ``False.rec #[mot, .proj ``PULift 0 x])
    for i in [0:nc] do
      let j := nc - 1 - i
      let next := r
      let .ctorInfo cv := ctors[j]! | throwError "not a constructor"
      let g ← goal j
      r ← withLocalDeclD `n nat fun n => do
        let z ← withLocalDeclD `x Ls[j]! fun x =>
          mkLambdaFVars #[x] (mkAppN mins[j]! (tupleProjs cv.numFields (.proj ``PULift 0 x)))
        let sc ← withLocalDeclD `m nat fun m => withLocalDeclD `ih (mkApp g m).headBeta fun ih =>
          mkLambdaFVars #[m, ih] (mkApp next m).headBeta
        mkLambdaFVars #[n] (← mkAppOptM ``Nat.rec #[some g, some z, some sc, some n])
    let fst := Expr.proj ``ImplAux.DPair 0 t
    let snd := Expr.proj ``ImplAux.DPair 1 t
    mkLambdaFVars xs (mkApp (mkApp r fst).headBeta snd)
  addDef (implName recName) rc.levelParams rty rval
  implIotaEqs I

/-! Types that are recursive in one argument -/

/-- The fields of a constructor at given parameters, with the type `X` in place of the type of
    a recursive argument (if `X` is given); the binders, and the position of the recursive
    argument. Later fields must not depend on it. -/
partial def withFields {α} [Inhabited α] (I : Name) (ctorTy : Expr) (X : Option Expr)
    (k : Array Expr → Option Nat → MetaM α) : MetaM α :=
  let rec go (ty : Expr) (fs : Array Expr) (p : Option Nat) : MetaM α := do
    match ty with
    | .forallE n d b bi =>
      let isRec := d.getAppFn.isConstOf I
      if isRec && p.isSome then throwError "more than one recursive argument"
      if !isRec && (d.find? (·.isConstOf I)).isSome then
        throwError "a recursive occurrence that is not an argument"
      let d' := match isRec, X with
        | true, some X => X
        | _, _ => d
      withLocalDecl n bi d' fun x => do
        if let some q := p then
          if d.containsFVar fs[q]!.fvarId! then throwError "a field depends on the recursive argument"
        go (b.instantiate1 x) (fs.push x) (if isRec then some fs.size else p)
    | _ => k fs p
  go ctorTy #[] none

/-- Is `I` such a type? -/
def isLinearRec (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.numIndices != 0 || !ind.isRec || ind.all.length != 1 || ind.isNested || ind.isUnsafe then
    return false
  if I == ``Nat then return false    -- there as it is
  let ok ← forallTelescope ind.type fun ps r => do
    if !(r.isSort && r.sortLevel!.isNeverZero) then return false
    try
      for c in ind.ctors do
        let ci ← getConstInfo c
        withFields I (← instantiateForall ci.type ps) none fun _ _ => pure ()
      return true
    catch _ => return false
  return ok

/-- The selector of a sum: `sels[j] = fun n => ` the type of what goes with the number `n + j`,
    for the summands `Ls` (already lifted to `Sort s`); nothing goes with other numbers. -/
def sumSels (s : Level) (Ls : Array Expr) : MetaM (Array Expr) := do
  let nat := mkConst ``Nat
  let junk := mkApp (.const ``PULift [s, Level.zero]) (mkConst ``False)
  let mut fns := #[mkLambda `n .default nat junk]
  for i in [0:Ls.size] do
    let j := Ls.size - 1 - i
    let next := fns[0]!
    let f ← withLocalDeclD `n nat fun n => do
      let sc ← withLocalDeclD `m nat fun m => withLocalDeclD `ih (mkSort s) fun ih =>
        mkLambdaFVars #[m, ih] (mkApp next m).headBeta
      mkLambdaFVars #[n]
        (mkApp4 (.const ``Nat.rec [Level.succ s]) (mkLambda `n .default nat (mkSort s)) Ls[j]! sc n)
    fns := #[f] ++ fns
  return fns

/-- By cases on the number of a sum: `fun n (x : sels[0] n) => _ : goal n x`, from
    `branch j x : goal j x` for `x : Ls[j]`. -/
def sumElim (Ls sels : Array Expr) (goal : Expr → Expr → Expr)
    (branch : Nat → Expr → MetaM Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let nc := Ls.size
  let mut r ← withLocalDeclD `n nat fun n =>
    withLocalDeclD `x (mkApp sels[nc]! n).headBeta fun x => do
      let mot ← withLocalDeclD `h (mkConst ``False) fun h =>
        mkLambdaFVars #[h] (goal (succs nc n) x)
      mkLambdaFVars #[n, x] (← mkAppM ``False.rec #[mot, .proj ``PULift 0 x])
  for i in [0:nc] do
    let j := nc - 1 - i
    let next := r
    let g ← withLocalDeclD `n nat fun n =>
      withLocalDeclD `x (mkApp sels[j]! n).headBeta fun x => do
        mkLambdaFVars #[n] (← mkForallFVars #[x] (goal (succs j n) x))
    r ← withLocalDeclD `n nat fun n => do
      let z ← withLocalDeclD `x Ls[j]! fun x => do mkLambdaFVars #[x] (← branch j x)
      let sc ← withLocalDeclD `m nat fun m => withLocalDeclD `ih (mkApp g m).headBeta fun ih =>
        mkLambdaFVars #[m, ih] (mkApp next m).headBeta
      mkLambdaFVars #[n] (← mkAppOptM ``Nat.rec #[some g, some z, some sc, some n])
  return r

/-- The implementation of a type that is recursive in one argument. -/
def implLinearRec (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let lvls := ind.levelParams
  let ctors ← ind.ctors.toArray.mapM getConstInfo
  let recName := mkRecName I
  let names : NameSet := ind.ctors.foldl (·.insert ·) (({} : NameSet).insert I |>.insert recName)
  let imp := toImpl names
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let s ← forallTelescope ind.type fun _ r => return r.sortLevel!
  let sortS := mkSort s
  let lift (F : Expr) : MetaM Expr := do return mkApp (.const ``PULift [s, ← getLevel F]) F
  let up (L x : Expr) : Expr := mkApp2 (.const ``PULift.up L.getAppFn.constLevels!) L.appArg! x
  let dpair (sel : Expr) := mkApp2 (.const ``ImplAux.DPair [Level.one, s]) nat sel
  let dmk (sel n x : Expr) := mkApp4 (.const ``ImplAux.DPair.mk [Level.one, s]) nat sel n x
  -- which constructors have a recursive argument, at which position
  let recPos ← forallTelescope ind.type fun ps _ =>
    ctors.mapM fun c => do
      withFields I (← instantiateForall c.type ps) none fun _ p => pure p
  let baseIdx := (Array.range ctors.size).filter fun j => recPos[j]!.isNone
  let recIdx := (Array.range ctors.size).filter fun j => recPos[j]!.isSome
  -- the summands: for the constructors without a recursive argument, and for the others with X
  let baseLs (ps : Array Expr) : MetaM (Array Expr) :=
    baseIdx.mapM fun j => do
      withFields I (← instantiateForall ctors[j]!.type ps) none fun fs _ => do lift (← tupleTy fs)
  let recLs (ps : Array Expr) (X : Expr) : MetaM (Array Expr) :=
    recIdx.mapM fun j => do
      withFields I (← instantiateForall ctors[j]!.type ps) (some X) fun fs _ => do lift (← tupleTy fs)
  -- the sum of the constructors with a recursive argument, as a function of X
  let recSel (ps : Array Expr) (X : Expr) : MetaM Expr := do
    return (← sumSels s (← recLs ps X))[0]!
  -- V
  let mkV (ps : Array Expr) : MetaM Expr := do
    let selB := (← sumSels s (← baseLs ps))[0]!
    let sc ← withLocalDeclD `m nat fun m => withLocalDeclD `ih sortS fun ih => do
      mkLambdaFVars #[m, ih] (dpair (← recSel ps ih))
    withLocalDeclD `n nat fun n =>
      mkLambdaFVars #[n]
        (mkApp4 (.const ``Nat.rec [Level.succ s]) (mkLambda `n .default nat sortS) (dpair selB) sc n)
  -- the type
  let tyVal ← forallTelescope ind.type fun ps _ => do
    mkLambdaFVars ps (dpair (← mkV ps))
  addDef (implName I) lvls ind.type tyVal
  -- the constructors
  for j in [0:ctors.size] do
    let c := ctors[j]!
    let .ctorInfo cv := c | throwError "not a constructor: {c.name}"
    let ty := imp c.type
    let val ← forallBoundedTelescope ty (some (np + cv.numFields)) fun xs _ => do
      let ps := xs.extract 0 np
      let fs := xs.extract np xs.size
      let V ← mkV ps
      match recPos[j]! with
      | none =>
        let Ls ← baseLs ps
        let sels ← sumSels s Ls
        let k := baseIdx.idxOf j
        let x := up Ls[k]! (← tupleVal fs)
        mkLambdaFVars xs (dmk V zero (dmk sels[0]! (succs k zero) x))
      | some p =>
        let r := fs[p]!
        let depth := Expr.proj ``ImplAux.DPair 0 r
        let X := (mkApp V depth).headBeta
        let Ls ← recLs ps X
        let sels ← sumSels s Ls
        let k := recIdx.idxOf j
        -- the tuple, with the value of the recursive argument in its place
        let tup ← withFields I (← instantiateForall c.type ps) (some X) fun fs' _ => do
          let t ← tupleVal fs'
          return t.replaceFVars fs' (fs.set! p (.proj ``ImplAux.DPair 1 r))
        let x := up Ls[k]! tup
        mkLambdaFVars xs (dmk V (mkApp (mkConst ``Nat.succ) depth) (dmk sels[0]! (succs k zero) x))
    addDef (implName c.name) c.levelParams ty val
  -- `rec`
  let rc ← getConstInfo recName
  let rty := imp rc.type
  let rval ← forallBoundedTelescope rty (some (np + 1 + ctors.size + 1)) fun xs _ => do
    let ps := xs.extract 0 np
    let motive := xs[np]!
    let mins := xs.extract (np + 1) (np + 1 + ctors.size)
    let t := xs[np + 1 + ctors.size]!
    let V ← mkV ps
    let Lb ← baseLs ps
    let selsB ← sumSels s Lb
    -- `fun n => (v : V n) → motive ⟨n, v⟩`
    let G ← withLocalDeclD `n nat fun n =>
      withLocalDeclD `v (mkApp V n).headBeta fun v => do
        mkLambdaFVars #[n] (← mkForallFVars #[v] (mkApp motive (dmk V n v)))
    -- depth zero
    let zeroBr ← withLocalDeclD `v (dpair selsB[0]!) fun v => do
      let e ← sumElim Lb selsB
        (fun tag x => mkApp motive (dmk V zero (dmk selsB[0]! tag x)))
        (fun k x => do
          let .ctorInfo cv := ctors[baseIdx[k]!]! | throwError "not a constructor"
          return mkAppN mins[baseIdx[k]!]! (tupleProjs cv.numFields (.proj ``PULift 0 x)))
      mkLambdaFVars #[v]
        (mkApp2 e (.proj ``ImplAux.DPair 0 v) (.proj ``ImplAux.DPair 1 v)).headBeta
    -- depth `m + 1`
    let succBr ← withLocalDeclD `m nat fun m =>
      withLocalDeclD `ih (mkApp G m).headBeta fun ih => do
        let X := (mkApp V m).headBeta
        let Lr ← recLs ps X
        let selsR ← sumSels s Lr
        let sm := mkApp (mkConst ``Nat.succ) m
        withLocalDeclD `v (dpair selsR[0]!) fun v => do
          let e ← sumElim Lr selsR
            (fun tag x => mkApp motive (dmk V sm (dmk selsR[0]! tag x)))
            (fun k x => do
              let j := recIdx[k]!
              let .ctorInfo cv := ctors[j]! | throwError "not a constructor"
              let p := recPos[j]!.get!
              let flds := tupleProjs cv.numFields (.proj ``PULift 0 x)
              let tail := flds[p]!
              return mkApp (mkAppN mins[j]! (flds.set! p (dmk V m tail))) (mkApp ih tail))
          mkLambdaFVars #[m, ih, v]
            (mkApp2 e (.proj ``ImplAux.DPair 0 v) (.proj ``ImplAux.DPair 1 v)).headBeta
    let e ← mkAppOptM ``Nat.rec #[some G, some zeroBr, some succBr, some (.proj ``ImplAux.DPair 0 t)]
    mkLambdaFVars xs (mkApp e (.proj ``ImplAux.DPair 1 t))
  addDef (implName recName) rc.levelParams rty rval
  implIotaEqs I

/-! The names of a recipe's constants: the label of a node with its selector, and the arity -/

def arityName (I : Name) : Name := `ImplAux.Arity ++ I
def selName (I : Name) : Name := `ImplAux.Sel ++ I
def labelName (I : Name) : Name := `ImplAux.Label ++ I

/-! Families: indexed, mutual and nested types -/

/-- A recursive field of a constructor: its position among the fields, the number of its type
    among the members of the group (its types, then the auxiliary types of a nested group), and
    its index arguments. -/
structure RecField where
  pos : Nat
  ty : Nat
  idx : Array Expr
  deriving Inhabited

/-- The number of the type of the group `Is` that `e` is an application of. -/
def groupIdx (Is : Array Name) (e : Expr) : Option Nat :=
  match e.getAppFn with
  | .const c _ => Is.findIdx? (· == c)
  | _ => none

def mentionsGroup (Is : Array Name) (e : Expr) : Bool :=
  (e.find? fun x => match x with | .const c _ => Is.contains c | _ => false).isSome

/-- Which member `e` is, with its index arguments: a type of the group `Is` (with `np`
    parameters), or one of the auxiliary types `auxs` (each a type at its parameters, numbered
    after the group; the indices follow the parameters). -/
def memberOf (Is : Array Name) (np : Nat) (auxs : Array Expr) (e : Expr) :
    Option (Nat × Array Expr) :=
  let args := e.getAppArgs
  let aux? := auxs.findIdx? fun d =>
    let k := d.getAppNumArgs
    k ≤ args.size && mkAppN e.getAppFn (args.extract 0 k) == d
  match aux? with
  | some a => some (Is.size + a, args.extract auxs[a]!.getAppNumArgs args.size)
  | none => (groupIdx Is e).map fun t => (t, args.extract np args.size)

/-- The fields of a constructor of the group `Is` (or of an auxiliary type `auxs`) at given
    parameters (`np` of them), its recursive fields, and the number and index arguments of the
    type it builds. A recursive field is of a member, at the parameters; other fields must not
    refer to the group, and neither other fields nor indices may depend on a recursive field. -/
partial def withFamFields {α} [Inhabited α] (Is : Array Name) (np : Nat) (auxs : Array Expr)
    (ctorTy : Expr) (k : Array Expr → Array RecField → Nat → Array Expr → MetaM α) : MetaM α :=
  let rec go (ty : Expr) (fs : Array Expr) (rs : Array RecField) : MetaM α := do
    match ty with
    | .forallE n d0 b bi =>
      -- a field of an auxiliary type at a function, `(fun _ => I) k`, is of `I`
      let d := d0.headBeta
      for r in rs do
        if d.containsFVar fs[r.pos]!.fvarId! then throwError "a field depends on a recursive field"
      let m? := memberOf Is np auxs d
      match m? with
      | some (t, _) =>
        if t < Is.size && d.getAppArgs.any (mentionsGroup Is) then
          throwError "a nested recursive occurrence"
      | none =>
        if mentionsGroup Is d then
          throwError "a recursive occurrence that is not a field of a type of the group"
      withLocalDecl n bi d fun x =>
        go (b.instantiate1 x) (fs.push x)
          (match m? with
           | some (t, idx) => rs.push { pos := fs.size, ty := t, idx }
           | none => rs)
    | body =>
      let some (t, idx) := memberOf Is np auxs body.headBeta | throwError "a constructor of another type"
      for r in rs do
        if idx.any (·.containsFVar fs[r.pos]!.fvarId!) then
          throwError "an index depends on a recursive field"
      k fs rs t idx
  go ctorTy #[] #[]

/-- The auxiliary types of a nested group (its nested occurrences, such as `List I` or
    `Vec I`) at the parameters `ps`, each its type applied to its parameters (without its
    indices): from the motives of the recursor after those of the types of the group. -/
def auxTypes (ind : InductiveVal) (ps : Array Expr) (us : Option (List Level) := none) :
    MetaM (Array Expr) := do
  if ind.numNested == 0 then return #[]
  let nt := ind.all.length
  let rc ← getConstInfo (mkRecName ind.all.head!)
  -- at given universe levels of the type (the first parameter of the recursor is its motive's)
  let ty := match us with
    | some us => rc.type.instantiateLevelParams rc.levelParams (Level.zero :: us)
    | none => rc.type
  forallBoundedTelescope (← instantiateForall ty ps) (some (nt + ind.numNested)) fun ms _ =>
    (ms.extract nt ms.size).mapM fun m => do
      forallTelescope (← inferType m) fun ys _ => do
        let d ← inferType ys.back!
        let .const C _ := d.getAppFn | throwError "an auxiliary type that is not inductive"
        let .inductInfo cnd ← getConstInfo C | throwError "an auxiliary type that is not inductive"
        return mkAppN d.getAppFn (d.getAppArgs.extract 0 cnd.numParams)

/-- Is `I` of a group of types that `implFamily` implements: recursive, indexed or mutual, in
    `Type u`, with constructors whose recursive occurrences are fields of types of the group or
    of its auxiliary types; these are inductive types (indexed ones too), not mutual or nested
    themselves, that eliminate into any sort? -/
def isFamily (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.isUnsafe then return false
  if !(ind.isRec || ind.numIndices != 0 || ind.all.length != 1) then return false
  -- `Nat` is there as it is; `List` cannot be: the trees of the implementation have lists of
  -- children (it is implemented by `implLinearRec`)
  if I == ``Nat || I == ``List then return false
  let Is := ind.all.toArray
  let np := ind.numParams
  try
    forallBoundedTelescope ind.type (some np) fun ps r => do
      let auxs ← auxTypes ind ps
      let sort ← forallTelescope r fun _ r => return r
      for d in auxs do
        let .const C cl := d.getAppFn | throwError "an auxiliary type that is not inductive"
        let .inductInfo cnd ← getConstInfo C | throwError "an auxiliary type that is not inductive"
        if cnd.all.length != 1 then throwError "an auxiliary type of a mutual group"
        -- a container that is nested itself: its own nested occurrences are auxiliary types too
        if cnd.numNested != 0 then
          unless (← auxTypes cnd d.getAppArgs (some cl)).all (auxs.contains ·) do
            throwError "an auxiliary type of another kind"
        if (← getConstInfo (mkRecName C)).levelParams.length != cnd.levelParams.length + 1 then
          throwError "an auxiliary type that eliminates into Prop only"
        let ok ← forallTelescope (← inferType d) fun _ r => isDefEq r sort
        unless ok do throwError "an auxiliary type in another sort"
        for c in cnd.ctors do
          let ci ← getConstInfo c
          let ty := ci.type.instantiateLevelParams ci.levelParams cl
          withFamFields Is np auxs (← instantiateForall ty d.getAppArgs) fun _ _ _ _ => pure ()
      for J in Is do
        let .inductInfo jnd ← getConstInfo J | throwError "not inductive"
        if jnd.numParams != np then throwError "parameters"
        let ok ← forallTelescope (← instantiateForall jnd.type ps) fun _ r =>
          return r.isSort && r.sortLevel!.dec.isSome
        if !ok then throwError "not in Type u"
        for c in jnd.ctors do
          let ci ← getConstInfo c
          withFamFields Is np auxs (← instantiateForall ci.type ps) fun _ _ _ _ => pure ()
    return true
  catch _ => return false

/-- `fun k => es[k]`, and `dflt` for larger `k`, all of type `T : Sort l`. -/
def selNat (T : Expr) (l : Level) (es : List Expr) (dflt : Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  match es with
  | [] => return mkLambda `k .default nat dflt
  | e :: rest => do
    let r ← selNat T l rest dflt
    withLocalDeclD `k nat fun k => do
      let sc ← withLocalDeclD `m nat fun m => withLocalDeclD `ih T fun ih =>
        mkLambdaFVars #[m, ih] (mkApp r m).headBeta
      mkLambdaFVars #[k] (mkApp4 (.const ``Nat.rec [l]) (mkLambda `n .default nat T) e sc k)

def sigSelName (I : Name) : Name := `ImplAux.ISel ++ I
def sigName (I : Name) : Name := `ImplAux.Sig ++ I
def outName (I : Name) : Name := `ImplAux.Out ++ I
def inpName (I : Name) : Name := `ImplAux.Inp ++ I
/-- Of an auxiliary type, by the name of its recursor (`I.rec_1`): encoding a value as a tree,
    and decoding the encoding gives the value. -/
def encName (R : Name) : Name := `ImplAux.Enc ++ R
def decEncName (R : Name) : Name := `ImplAux.DecEnc ++ R
/-- Of a nested group: decoding trees of the auxiliary types (its motive and function for the
    nodes), and encoding the decoded tree gives the tree. -/
def decMName (I : Name) : Name := `ImplAux.DecM ++ I
def decNdName (I : Name) : Name := `ImplAux.DecNd ++ I
def decName (I : Name) : Name := `ImplAux.Dec ++ I
def encDecName (I : Name) : Name := `ImplAux.EncDec ++ I

/-- Local declarations of the given types, all of name `nm`. -/
def withDecls {α} (nm : Name) : List Expr → (Array Expr → MetaM α) → (acc : Array Expr := #[]) →
    MetaM α
  | [], k, acc => k acc
  | t :: rest, k, acc => withLocalDeclD nm t fun x => withDecls nm rest k (acc.push x)

/-- The implementation of a group of types (`ind.all` of `I`), by `ImplAux.Rose.Fam N S ar out inp`:
    `N` is the sum of the other fields of all constructors of the group, `S` the sum of the index
    tuples of the types (a type's number with its indices: the signature), `ar` the number of
    recursive fields of a constructor, `out` the signature of the type a constructor builds and
    `inp n k` that of its `k`-th recursive field. A type at its indices is `Fam` at its signature;
    a constructor is `ImplAux.Rose.mkNodeI`; every recursor is `ImplAux.Rose.recI` at the motive
    by signature, with one function for the nodes that takes the children apart by `caseNil` and
    `caseCons` and carries the motive along the signature by `atNode`. The equations of the
    recursors hold by `ImplAux.Rose.recI_node`.

    A nested group has auxiliary types, the nested occurrences (`List I`): they are members too,
    with the constructors of their types (`List.nil`, `List.cons`) as nodes. A field of such a
    type is a value of it (a list) in the implementation, and its tree is that value encoded
    (`ImplAux.Enc`, by the recursor of its type); the recursors give the motive of an auxiliary
    type at the decoded tree (`ImplAux.Dec`, by `recI`). Encoding a decoded tree gives the tree
    and decoding an encoded value the value only by proofs (`ImplAux.EncDec`, `ImplAux.DecEnc`):
    the recursors carry their results along these, by `cast`, and their equations take the casts
    apart by `ImplAux.Rose.cast_arg`. -/
def implFamily (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let Is := ind.all.toArray
  let I0 := Is[0]!
  let np := ind.numParams
  let lvls := ind.levelParams
  let lps := lvls.map mkLevelParam
  let inds ← Is.mapM fun J => do
    let .inductInfo jnd ← getConstInfo J | throwError "not an inductive type: {J}"
    return jnd
  let nt := Is.size
  let na := ind.numNested
  let nm := nt + na
  let auxRecs := (Array.range na).map fun a => I0.str s!"rec_{a + 1}"
  -- the auxiliary types as functions of the parameters
  let auxFns ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    (← auxTypes ind ps).mapM (mkLambdaFVars ps ·)
  let auxAt (ps : Array Expr) (a : Nat) : Expr := auxFns[a]!.beta ps
  let auxsAt (ps : Array Expr) : Array Expr := (Array.range na).map (auxAt ps)
  -- their numbers of indices
  let auxNIdx ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    (← auxTypes ind ps).mapM fun d => do
      let .inductInfo cnd ← getConstInfo d.getAppFn.constName! | throwError "not inductive"
      pure cnd.numIndices
  -- the constructors: of the types of the group, then of the auxiliary types
  let mut ctorNs : Array Name := #[]
  for jnd in inds do
    for c in jnd.ctors do ctorNs := ctorNs.push c
  let ncP := ctorNs.size
  let mut auxOfM : Array Nat := #[]
  for a in [0:na] do
    let .recInfo rv ← getConstInfo auxRecs[a]! | throwError "not a recursor: {auxRecs[a]!}"
    for rule in rv.rules do
      ctorNs := ctorNs.push rule.ctor
      auxOfM := auxOfM.push a
  let ctorNames := ctorNs
  let auxOf := auxOfM
  let nc := ctorNames.size
  let ctors ← ctorNames.mapM getConstInfo
  let numFields (j : Nat) : Nat := match ctors[j]! with
    | .ctorInfo cv => cv.numFields
    | _ => 0
  let mut names : NameSet := {}
  for jnd in inds do
    names := names.insert jnd.name |>.insert (mkRecName jnd.name)
    for c in jnd.ctors do names := names.insert c
  for R in auxRecs do names := names.insert R
  let imp := toImpl names
  let ctorTyAt (ps : Array Expr) (j : Nat) : MetaM Expr := do
    if j < ncP then instantiateForall ctors[j]!.type ps
    else
      let d := auxAt ps auxOf[j - ncP]!
      let ci := ctors[j]!
      instantiateForall (ci.type.instantiateLevelParams ci.levelParams d.getAppFn.constLevels!)
        d.getAppArgs
  -- an auxiliary constructor at its parameters, in the implementation
  let auxCtor (ps : Array Expr) (j : Nat) : Expr :=
    let d := imp (auxAt ps auxOf[j - ncP]!)
    mkAppN (.const ctorNames[j]! d.getAppFn.constLevels!) d.getAppArgs
  let auxCtorsOf (a : Nat) : Array Nat :=
    (Array.range nc).filter fun j => ncP ≤ j && auxOf[j - ncP]! == a
  let s0 ← forallTelescope ind.type fun _ r => return r.sortLevel!
  let some u := s0.dec | throwError "not in Type u: {I}"
  let s := Level.succ u
  let lift (F : Expr) : MetaM Expr := do return mkApp (.const ``PULift [s, ← getLevel F]) F
  let up (L x : Expr) : Expr := mkApp2 (.const ``PULift.up L.getAppFn.constLevels!) L.appArg! x
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let dpair (sel : Expr) := mkApp2 (.const ``ImplAux.DPair [Level.one, s]) nat sel
  let dmk (sel n x : Expr) := mkApp4 (.const ``ImplAux.DPair.mk [Level.one, s]) nat sel n x
  let E := mkConst ``PEmpty [s]
  -- the fields of constructor `j` at `ps`, with what `withFamFields` gives
  let atCtor {α} [Inhabited α] (ps : Array Expr) (j : Nat)
      (k : Array Expr → Array RecField → Nat → Array Expr → MetaM α) : MetaM α := do
    withFamFields Is np (auxsAt ps) (← ctorTyAt ps j) k
  -- the shape of the constructors: positions and members of the recursive fields, the member
  let shapes : Array (Array (Nat × Nat) × Nat) ← forallBoundedTelescope ind.type (some np) fun ps _ =>
    (Array.range nc).mapM fun j => atCtor ps j fun _ rs t _ => pure (rs.map fun r => (r.pos, r.ty), t)
  let recPos : Array (Array Nat) := shapes.map fun (rs, _) => rs.map (·.1)
  let recTy : Array (Array Nat) := shapes.map fun (rs, _) => rs.map (·.2)
  let others (j : Nat) (fs : Array Expr) : Array Expr :=
    (Array.range fs.size).filter (!recPos[j]!.contains ·) |>.map (fs[·]!)
  -- the indices of the recursive fields of constructor `j`: with the fields `fs`, and from the
  -- value `x` in a label (the other fields as its projections)
  let kidIdxF (ps : Array Expr) (j : Nat) (fs : Array Expr) : MetaM (Array (Array Expr)) :=
    atCtor ps j fun fs' rs _ _ => pure (rs.map fun r => r.idx.map (·.replaceFVars fs' fs))
  let kidIdxX (ps : Array Expr) (j : Nat) (x : Expr) : MetaM (Array (Array Expr)) :=
    atCtor ps j fun fs' rs _ _ => do
      let os := others j fs'
      let vals := tupleProjs os.size (.proj ``PULift 0 x)
      pure (rs.map fun r => r.idx.map (·.replaceFVars os vals))
  -- the indices of the type that constructor `j` builds, with the fields `vs`
  let ctorIdx (ps : Array Expr) (j : Nat) (vs : Array Expr) : MetaM (Array Expr) := do
    let body ← instantiateForall (← ctorTyAt ps j) vs
    let k := if j < ncP then np else (auxAt ps auxOf[j - ncP]!).getAppNumArgs
    return body.getAppArgs.extract k body.getAppArgs.size
  -- the fields `vs` of constructor `j` with the `i`-th recursive one replaced by `f i`
  let fillRec (j : Nat) (vs : Array Expr) (f : Nat → Expr) : Array Expr := Id.run do
    let mut out := vs
    for i in [0:recPos[j]!.size] do out := out.set! recPos[j]![i]! (f i)
    return out
  let setAt (vs : Array Expr) (pos : Array Nat) (zs : Array Expr) : Array Expr := Id.run do
    let mut out := vs
    for i in [0:pos.size] do out := out.set! pos[i]! zs[i]!
    return out
  -- the units of encoding: an auxiliary type by the recursor of its type; or, for a container
  -- that is nested itself, its type with its own nested occurrences (auxiliary types too), by
  -- the recursors of the container, in the order of their motives
  let units : Array (Array Nat) ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let auxs := auxsAt ps
    let mut us : Array (Array Nat) := #[]
    let mut taken : Array Nat := #[]
    for a in [0:na] do
      let d := auxs[a]!
      let .inductInfo cnd ← getConstInfo d.getAppFn.constName! | throwError "not inductive"
      if cnd.numNested != 0 then
        let ms ← (← auxTypes cnd d.getAppArgs (some d.getAppFn.constLevels!)).mapM fun e =>
          match auxs.findIdx? (· == e) with
          | some b => pure b
          | none => throwError "a nested occurrence of a container that is not one of the group"
        let u := #[a] ++ ms
        if u.any (taken.contains ·) then throwError "auxiliary types of two containers: {I}"
        us := us.push u
        taken := taken ++ u
    for a in [0:na] do
      unless taken.contains a do us := us.push #[a]
    return us
  -- the units in an order in which each comes after the others its constructors use
  let mut orderM : Array (Array Nat) := #[]
  let mut todo : List (Array Nat) := units.toList
  while !todo.isEmpty do
    let done := orderM.flatten
    let ready := todo.filter fun u => u.all fun a => (auxCtorsOf a).all fun j =>
      recTy[j]!.all fun t => t < nt || u.contains (t - nt) || done.contains (t - nt)
    if ready.isEmpty then throwError "auxiliary types that contain each other: {I}"
    orderM := orderM ++ ready.toArray
    todo := todo.filter (!ready.contains ·)
  let order := orderM
  -- labels
  let nodeLs (ps : Array Expr) : MetaM (Array Expr) :=
    (Array.range nc).mapM fun j => atCtor ps j fun fs _ _ _ => do lift (← tupleTy (others j fs))
  let selTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    mkForallFVars ps (← mkArrow nat (mkSort s))
  let selVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    mkLambdaFVars ps (← sumSels s (← nodeLs ps))[0]!
  addDef (selName I0) lvls selTy selVal
  let selAt (ps : Array Expr) := mkAppN (.const (selName I0) lps) ps
  let labelTy ← forallBoundedTelescope ind.type (some np) fun ps _ => mkForallFVars ps (mkSort s)
  let labelVal ← forallBoundedTelescope ind.type (some np) fun ps _ => mkLambdaFVars ps (dpair (selAt ps))
  addDef (labelName I0) lvls labelTy labelVal
  let mkN (ps : Array Expr) : MetaM (Expr × Array Expr × Array Expr) := do
    let Ls ← nodeLs ps
    let sels ← sumSels s Ls
    return (mkAppN (.const (labelName I0) lps) ps, sels.set! 0 (selAt ps), Ls)
  -- signatures: the number of a member with the tuple of its indices
  let memTy (ps : Array Expr) (t : Nat) : MetaM Expr :=
    if t < nt then instantiateForall inds[t]!.type ps else inferType (auxAt ps (t - nt))
  let numIdx (t : Nat) : Nat := if t < nt then inds[t]!.numIndices else auxNIdx[t - nt]!
  let idxLs (ps : Array Expr) : MetaM (Array Expr) :=
    (Array.range nm).mapM fun t => do
      forallTelescope (← memTy ps t) fun is _ => do lift (← tupleTy is)
  let sselVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    mkLambdaFVars ps (← sumSels s (← idxLs ps))[0]!
  addDef (sigSelName I0) lvls selTy sselVal
  let sselAt (ps : Array Expr) := mkAppN (.const (sigSelName I0) lps) ps
  let sigVal ← forallBoundedTelescope ind.type (some np) fun ps _ => mkLambdaFVars ps (dpair (sselAt ps))
  addDef (sigName I0) lvls labelTy sigVal
  let mkS (ps : Array Expr) : MetaM (Expr × Array Expr × Array Expr) := do
    let Ls ← idxLs ps
    let sels ← sumSels s Ls
    return (mkAppN (.const (sigName I0) lps) ps, sels.set! 0 (sselAt ps), Ls)
  -- the signature of member `t` at the indices `vs`
  let sigAt (ps : Array Expr) (t : Nat) (vs : Array Expr) : MetaM Expr := do
    let (_, ssels, sLs) ← mkS ps
    forallTelescope (← memTy ps t) fun is _ => do
      let e := dmk ssels[0]! (succs t zero) (up sLs[t]! (← tupleVal is))
      return (e.abstract is).instantiateRev vs
  let sAux (ps : Array Expr) (a : Nat) (is : Array Expr) : MetaM Expr := sigAt ps (nt + a) is
  -- the arity
  let arTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let (N, _, _) ← mkN ps
    mkForallFVars ps (← mkArrow N nat)
  let arVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let (N, _, _) ← mkN ps
    let f ← selNat nat Level.one (recPos.toList.map fun rs => succs rs.size zero) zero
    withLocalDeclD `n N fun n => mkLambdaFVars (ps.push n) (mkApp f (.proj ``ImplAux.DPair 0 n)).headBeta
  addDef (arityName I0) lvls arTy arVal
  let arAt (ps : Array Expr) := mkAppN (.const (arityName I0) lps) ps
  -- at constructor `j`, from the label value `x`: the signatures of what it builds and of its
  -- recursive fields
  let sigsAt (ps : Array Expr) (j : Nat) (x : Expr) : MetaM (Expr × Array Expr) := do
    atCtor ps j fun fs rs t idx => do
      let os := others j fs
      let vals := tupleProjs os.size (.proj ``PULift 0 x)
      let sub (e : Expr) : Expr := e.replaceFVars os vals
      let own ← sigAt ps t (idx.map sub)
      let kids ← rs.mapM fun r => sigAt ps r.ty (r.idx.map sub)
      return (own, kids)
  let outTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let (N, _, _) ← mkN ps
    let (S, _, _) ← mkS ps
    mkForallFVars ps (← mkArrow N S)
  let outVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let (N, sels, Ls) ← mkN ps
    let (S, _, _) ← mkS ps
    let e ← sumElim Ls sels (fun _ _ => S) fun j x => do return (← sigsAt ps j x).1
    withLocalDeclD `n N fun n =>
      mkLambdaFVars (ps.push n) (mkApp2 e (.proj ``ImplAux.DPair 0 n) (.proj ``ImplAux.DPair 1 n)).headBeta
  addDef (outName I0) lvls outTy outVal
  let outAt (ps : Array Expr) := mkAppN (.const (outName I0) lps) ps
  let inpTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let (N, _, _) ← mkN ps
    let (S, _, _) ← mkS ps
    mkForallFVars ps (← mkArrow N (← mkArrow nat S))
  let inpVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
    let (N, sels, Ls) ← mkN ps
    let (S, _, _) ← mkS ps
    let SN ← mkArrow nat S
    let e ← sumElim Ls sels (fun _ _ => SN) fun j x => do
      let (own, kids) ← sigsAt ps j x
      selNat S s kids.toList own
    withLocalDeclD `n N fun n =>
      mkLambdaFVars (ps.push n) (mkApp2 e (.proj ``ImplAux.DPair 0 n) (.proj ``ImplAux.DPair 1 n)).headBeta
  addDef (inpName I0) lvls inpTy inpVal
  let inpAt (ps : Array Expr) := mkAppN (.const (inpName I0) lps) ps
  -- the generic constants at the parameters
  let gen (ps : Array Expr) : MetaM (Array Expr) := do
    let (N, _, _) ← mkN ps
    let (S, _, _) ← mkS ps
    return #[N, S, arAt ps, outAt ps, inpAt ps]
  let rose (N : Expr) := mkApp2 (.const ``ImplAux.Rose [u]) E N
  let fam (g : Array Expr) (sg : Expr) := mkAppN (.const ``ImplAux.Rose.Fam [u]) (g.push sg)
  -- the types
  for t in [0:nt] do
    let jnd := inds[t]!
    let val ← forallTelescope jnd.type fun xs _ => do
      let ps := xs.extract 0 np
      let is := xs.extract np xs.size
      mkLambdaFVars xs (fam (← gen ps) (← sigAt ps t is))
    addDef (implName jnd.name) lvls jnd.type val
  let listOf (T : Expr) (xs : Array Expr) : Expr :=
    xs.foldr (fun x acc => mkApp3 (.const ``List.cons [u]) T x acc) (mkApp (.const ``List.nil [u]) T)
  let mkAnd (a b : Expr) := mkApp2 (mkConst ``And) a b
  let andI (a b pa pb : Expr) := mkApp4 (mkConst ``And.intro) a b pa pb
  let andL (a b p : Expr) := mkApp3 (mkConst ``And.left) a b p
  let andR (a b p : Expr) := mkApp3 (mkConst ``And.right) a b p
  -- the propositions about trees, at the generic constants `g`
  let wfI (g : Array Expr) (r : Expr) := mkAppN (.const ``ImplAux.Rose.WfI [u]) (g.push r)
  let sigOf (g : Array Expr) (r : Expr) := mkAppN (.const ``ImplAux.Rose.sigOf [u]) #[g[0]!, g[1]!, g[3]!, r]
  let sigEq (g : Array Expr) (r sg : Expr) := mkApp3 (.const ``Eq [s]) g[1]! (sigOf g r) sg
  let ndIc (g : Array Expr) := mkAppN (.const ``ImplAux.Rose.ndI [u]) g
  let allRecP (g : Array Expr) (cs : Expr) :=
    mkAppN (.const ``ImplAux.Rose.allRec [u, Level.one])
      #[E, g[0]!, mkLambda `r .default (rose g[0]!) (mkSort Level.zero),
        mkApp (.const ``ImplAux.Rose.lfW [u]) E, ndIc g, cs]
  let allBT (g : Array Expr) (cs : Expr) :=
    mkAppN (.const ``ImplAux.Rose.AllB [u]) #[E, g[0]!, cs, allRecP g cs]
  let kidsFrom (g : Array Expr) (n cs k : Expr) :=
    mkAppN (.const ``ImplAux.Rose.KidsFrom [u]) #[g[0]!, g[1]!, g[3]!, mkApp g[4]! n, cs, k]
  let kidsOk (g : Array Expr) (n cs : Expr) :=
    mkAppN (.const ``ImplAux.Rose.KidsOk [u]) #[g[0]!, g[1]!, g[3]!, mkApp g[4]! n, cs]
  let lenT (g : Array Expr) (n cs : Expr) :=
    mkApp3 (.const ``Eq [Level.one]) nat (mkApp2 (.const ``ImplAux.Rose.len [u]) (rose g[0]!) cs)
      (mkApp g[2]! n)
  let nodeE (g : Array Expr) (n cs : Expr) := mkAppN (.const ``ImplAux.Rose.node [u]) #[E, g[0]!, n, cs]
  let outN (g : Array Expr) (n : Expr) := mkApp g[3]! n
  let inpN (g : Array Expr) (n : Expr) (i : Nat) := mkApp2 g[4]! n (succs i zero)
  let pred (g : Array Expr) (sg : Expr) :=
    mkLambda `r .default (rose g[0]!) (mkAnd (wfI g (.bvar 0)) (sigEq g (.bvar 0) sg))
  let subMk (g : Array Expr) (sg r h : Expr) :=
    mkAppN (.const ``Subtype.mk [s]) #[rose g[0]!, pred g sg, r, h]
  -- the node with label `n` and the children `fams` (elements of `Fam`), of the type at `out n`
  let nodeWithRaw (ps : Array Expr) (n : Expr) (fams : Array Expr) : MetaM Expr := do
    let g ← gen ps
    let R := rose g[0]!
    let as := fams.map (Expr.proj ``Subtype 0 ·)
    let cs := listOf R as
    -- `AllB cs _` and `KidsOk cs`, element by element
    let mut allB := mkConst ``True.intro
    let mut kids := mkConst ``True.intro
    for i' in [0:as.size] do
      let i := as.size - 1 - i'
      let rest := listOf R (as.extract (i + 1) as.size)
      let pf := Expr.proj ``Subtype 1 fams[i]!
      let wfT := wfI g as[i]!
      let sgT := sigEq g as[i]! (inpN g n i)
      allB := andI wfT (allBT g rest) (andL wfT sgT pf) allB
      kids := andI sgT (kidsFrom g n rest (succs (i + 1) zero)) (andR wfT sgT pf) kids
    let h := andI (lenT g n cs) (mkAnd (allBT g cs) (kidsOk g n cs))
      (← mkEqRefl (succs as.size zero)) (andI (allBT g cs) (kidsOk g n cs) allB kids)
    let sig := outN g n
    return mkAppN (.const ``ImplAux.Rose.mkNodeI [u]) (g ++ #[n, cs, h, sig, ← mkEqRefl sig])
  -- the value in the label of constructor `j` with the fields `fs` (local declarations), and
  -- the label with a value `x`
  let labelX (ps : Array Expr) (j : Nat) (fs : Array Expr) : MetaM Expr := do
    let (_, _, Ls) ← mkN ps
    return up Ls[j]! (← tupleVal (others j fs))
  let labelN (ps : Array Expr) (j : Nat) (x : Expr) : MetaM Expr := do
    let (_, sels, _) ← mkN ps
    return dmk sels[0]! (succs j zero) x
  -- the nodes of constructor `j`, from the value in the label and the children, as constants:
  -- the proofs mention them often
  let nodeName (j : Nat) : Name :=
    if j < ncP then `ImplAux.Node ++ I0 ++ ctorNames[j]!
    else `ImplAux.Node ++ auxRecs[auxOf[j - ncP]!]! ++ ctorNames[j]!
  for j in [0:nc] do
    let (ty, val) ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      let g ← gen ps
      let (_, _, Ls) ← mkN ps
      withLocalDeclD `x Ls[j]! fun x => do
        let n ← labelN ps j x
        withDecls `z ((List.range recPos[j]!.size).map fun i => fam g (inpN g n i)) fun zs => do
          let xs := ps ++ #[x] ++ zs
          return (← mkForallFVars xs (fam g (outN g n)), ← mkLambdaFVars xs (← nodeWithRaw ps n zs))
    addDef (nodeName j) lvls ty val
  let nodeWith (ps : Array Expr) (j : Nat) (x : Expr) (fams : Array Expr) : Expr :=
    mkAppN (.const (nodeName j) lps) (ps ++ #[x] ++ fams)
  let encAt (ps : Array Expr) (a : Nat) (is : Array Expr) (c : Expr) : Expr :=
    mkAppN (.const (encName auxRecs[a]!) lps) (ps ++ is |>.push c)
  -- the children of constructor `j` with the fields `fs`: the fields of auxiliary types encoded
  let famsOf (ps : Array Expr) (j : Nat) (fs : Array Expr) : MetaM (Array Expr) := do
    let kis ← kidIdxF ps j fs
    return (Array.range recPos[j]!.size).map fun i =>
      let t := recTy[j]![i]!
      let f := fs[recPos[j]![i]!]!
      if t < nt then f else encAt ps (t - nt) kis[i]! f
  let decAt (ps : Array Expr) (sg x : Expr) : Expr := mkAppN (.const (decName I0) lps) (ps ++ #[sg, x])
  let decMAt (ps : Array Expr) : Expr := mkAppN (.const (decMName I0) lps) ps
  let decNdAt (ps : Array Expr) : Expr := mkAppN (.const (decNdName I0) lps) ps
  let encDecAt (ps : Array Expr) (sg x : Expr) : Expr :=
    mkAppN (.const (encDecName I0) lps) (ps ++ #[sg, x])
  let decEncAt (ps : Array Expr) (a : Nat) (is : Array Expr) (c : Expr) : Expr :=
    mkAppN (.const (decEncName auxRecs[a]!) lps) (ps ++ is |>.push c)
  let congrA (A B : Expr) (lA lB : Level) (a₁ a₂ f h : Expr) : Expr :=
    mkAppN (.const ``congrArg [lA, lB]) #[A, B, a₁, a₂, f, h]
  let castE (v : Level) (α β e x : Expr) : Expr := mkAppN (.const ``cast [v]) #[α, β, e, x]
  let transE (l : Level) (T a b c p q : Expr) : Expr := mkAppN (.const ``Eq.trans [l]) #[T, a, b, c, p, q]
  let recINode (v : Level) (g : Array Expr) (M nd n cs sg h : Expr) : Expr :=
    mkAppN (.const ``ImplAux.Rose.recI_node [u, v]) (g ++ #[M, nd, n, cs, sg, h])
  -- `build xs = build ys` from `hs[i] : xs[i] = ys[i]` (of type `tys[i]`), one after the other
  let chain (T : Expr) (tys : Array Expr) (build : Array Expr → MetaM Expr) (xs ys hs : Array Expr) :
      MetaM Expr := do
    let lT ← getLevel T
    if xs.isEmpty then return mkApp2 (.const ``Eq.refl [lT]) T (← build xs)
    let mut proof : Option Expr := none
    let mut cur := xs
    for i in [0:xs.size] do
      let next := cur.set! i ys[i]!
      let c := cur
      let f ← withLocalDeclD `z tys[i]! fun z => do mkLambdaFVars #[z] (← build (c.set! i z))
      let step := congrA tys[i]! T (← getLevel tys[i]!) lT xs[i]! ys[i]! f hs[i]!
      match proof with
      | none => proof := some step
      | some p =>
        let b₀ ← build xs
        let b₁ ← build cur
        let b₂ ← build next
        proof := some (transE lT T b₀ b₁ b₂ p step)
      cur := next
    return proof.get!
  -- a motive by signature: `fun s x => ` what `atMem t sg ivs x` gives at the signature `sg` of
  -- member `t` with the indices `ivs`
  let mkM (ps : Array Expr) (v : Level) (atMem : Nat → Expr → Array Expr → Expr → MetaM Expr) :
      MetaM Expr := do
    let (S, ssels, sLs) ← mkS ps
    let g ← gen ps
    let msel ← sumElim sLs ssels
      (fun tag d => Expr.forallE `x (fam g (dmk ssels[0]! tag d)) (mkSort v) .default)
      (fun t' d => do
        let ivs := tupleProjs (numIdx t') (.proj ``PULift 0 d)
        let sg := dmk ssels[0]! (succs t' zero) d
        withLocalDeclD `x (fam g sg) fun x => do mkLambdaFVars #[x] (← atMem t' sg ivs x))
    withLocalDeclD `s S fun sv => withLocalDeclD `x (fam g sv) fun x =>
      mkLambdaFVars #[sv, x] (mkApp3 msel (.proj ``ImplAux.DPair 0 sv) (.proj ``ImplAux.DPair 1 sv) x)
  -- the function for the nodes of `recI` at the motive `M` (into `Sort v`), from what goes at a
  -- node of constructor `j`: `minor j nj cs h0 args subs ihs : M (out nj) ⟨node nj cs, h0⟩`, where
  -- `args` are the fields with the children `subs` (elements of `Fam`) in place of the recursive
  -- ones, and `ihs` what the recursion gives at the children
  let mkNd (ps : Array Expr) (v : Level) (M : Expr)
      (minor : Nat → Expr → Expr → Expr → Expr → Array Expr → Array Expr → Array Expr → MetaM Expr) :
      MetaM Expr := do
    let g ← gen ps
    let (N, sels, Ls) ← mkN ps
    let R := rose N
    let listR := mkApp (.const ``List [u]) R
    let gM := g.push M
    let MWI := mkAppN (.const ``ImplAux.Rose.MWI [u, v]) gM
    let below (cs : Expr) :=
      mkAppN (.const ``ImplAux.Rose.Below [u, Level.imax s v]) #[E, N, MWI, cs]
    let node (n cs : Expr) := nodeE g n cs
    withLocalDeclD `n N fun n => withLocalDeclD `cs listR fun cs =>
      withLocalDeclD `b (below cs) fun b => do
        let e ← sumElim Ls sels
          (fun tag x => mkApp MWI (node (dmk sels[0]! tag x) cs))
          (fun j x => do
            let nj := dmk sels[0]! (succs j zero) x
            let rs := recPos[j]!
            let k := rs.size
            let h0T (c : Expr) := mkAnd (wfI g (node nj c)) (sigEq g (node nj c) (outN g nj))
            -- `P cs' = Below MWI cs' → (h0 : _) → M (out nj) ⟨node nj cs', h0⟩`
            let P ← withLocalDeclD `cs listR fun c => do
              let goal ← withLocalDeclD `h0 (h0T c) fun h0 => do
                mkForallFVars #[h0] (mkApp2 M (outN g nj) (subMk g (outN g nj) (node nj c) h0))
              mkLambdaFVars #[c] (← mkArrow (below c) goal)
            let vP ← withLocalDeclD `cs listR fun c => getLevel (mkApp P c).headBeta
            let atKids (as : Array Expr) : MetaM Expr := do
              let csK := listOf R as
              withLocalDeclD `b (below csK) fun b => withLocalDeclD `h0 (h0T csK) fun h0 => do
                let parts := mkAppN (.const ``ImplAux.Rose.wfI_parts [u])
                  (g ++ #[nj, csK, andL (wfI g (node nj csK)) (sigEq g (node nj csK) (outN g nj)) h0])
                let restT := mkAnd (allBT g csK) (kidsOk g nj csK)
                let rest0 := andR (lenT g nj csK) restT parts
                let mut allB := andL (allBT g csK) (kidsOk g nj csK) rest0
                let mut kids := andR (allBT g csK) (kidsOk g nj csK) rest0
                let mut bl := b
                let mut subs := #[]
                let mut ihs := #[]
                for i in [0:k] do
                  let rest := listOf R (as.extract (i + 1) k)
                  let wfT := wfI g as[i]!
                  let sgT := sigEq g as[i]! (inpN g nj i)
                  let wf := andL wfT (allBT g rest) allB
                  allB := andR wfT (allBT g rest) allB
                  let kT := kidsFrom g nj rest (succs (i + 1) zero)
                  let sg := andL sgT kT kids
                  kids := andR sgT kT kids
                  let pf := andI wfT sgT wf sg
                  subs := subs.push (subMk g (inpN g nj i) as[i]! pf)
                  ihs := ihs.push (mkApp2 (Expr.proj ``PProd 0 bl) (inpN g nj i) pf)
                  bl := .proj ``PProd 1 bl
                let oth := tupleProjs (numFields j - k) (.proj ``PULift 0 x)
                let mut args := #[]
                let mut oi := 0
                let mut ri := 0
                for f in [0:numFields j] do
                  if rs.contains f then
                    args := args.push subs[ri]!
                    ri := ri + 1
                  else
                    args := args.push oth[oi]!
                    oi := oi + 1
                mkLambdaFVars #[b, h0] (← minor j x nj csK h0 args subs ihs)
            let rec go (i : Nat) (P : Expr) (as : Array Expr) : MetaM Expr := do
              match i with
              | 0 =>
                let x ← atKids as
                return mkAppN (.const ``ImplAux.Rose.caseNil [u, vP]) #[R, P, x]
              | i + 1 =>
                let f ← withLocalDeclD `a R fun a => withLocalDeclD `t listR fun tl => do
                  let htTy ← mkEq (mkApp2 (.const ``ImplAux.Rose.len [u]) R tl) (succs i zero)
                  withLocalDeclD `ht htTy fun ht => do
                    let P' ← withLocalDeclD `cs listR fun c => do
                      mkLambdaFVars #[c] (mkApp P (mkApp3 (.const ``List.cons [u]) R a c)).headBeta
                    mkLambdaFVars #[a, tl, ht] (mkApp2 (← go i P' (as.push a)) tl ht)
                return mkAppN (.const ``ImplAux.Rose.caseCons [u, vP]) #[R, P, succs i zero, f]
            let split ← go k P #[]
            let f ← withLocalDeclD `h0 (h0T cs) fun h0 => do
              let parts := mkAppN (.const ``ImplAux.Rose.wfI_parts [u])
                (g ++ #[nj, cs, andL (wfI g (node nj cs)) (sigEq g (node nj cs) (outN g nj)) h0])
              let hl := andL (lenT g nj cs) (mkAnd (allBT g cs) (kidsOk g nj cs)) parts
              mkLambdaFVars #[h0] (mkAppN split #[cs, hl, b, h0])
            return mkAppN (.const ``ImplAux.Rose.atNode [u, v]) (gM ++ #[nj, cs, f]))
        mkLambdaFVars #[n, cs, b] (mkApp2 e (.proj ``ImplAux.DPair 0 n) (.proj ``ImplAux.DPair 1 n)).headBeta
  -- the recursor of a unit's container for its `k`-th member, at the motives `mots` and the minor
  -- premises built by `minor` from the fields `fs`, their indices `kis`, the positions of the
  -- fields of members of the unit (`selfIdx`) and the inductive hypotheses for them `ihs`
  let unitRec (ps : Array Expr) (u : Array Nat) (k : Nat) (lv : Level) (mots : Array Expr)
      (ihTy : Nat → Array Expr → Expr → MetaM Expr)
      (minor : Nat → Array Expr → Array (Array Expr) → Array Nat → Array Expr → MetaM Expr) :
      MetaM Expr := do
    let d0 := imp (auxAt ps u[0]!)
    let C := d0.getAppFn.constName!
    let mins ← u.flatMap auxCtorsOf |>.mapM fun j => do
      forallBoundedTelescope (imp (← ctorTyAt ps j)) (some (numFields j)) fun fs _ => do
        let kis ← kidIdxF ps j fs
        let selfIdx := (Array.range recPos[j]!.size).filter fun i =>
          nt ≤ recTy[j]![i]! && u.contains (recTy[j]![i]! - nt)
        let ihTys ← selfIdx.toList.mapM fun i =>
          ihTy (recTy[j]![i]! - nt) kis[i]! fs[recPos[j]![i]!]!
        withDecls `ih ihTys fun ihs => do
          mkLambdaFVars (fs ++ ihs) (← minor j fs kis selfIdx ihs)
    let recName := if k == 0 then mkRecName C else C.str s!"rec_{k}"
    return mkAppN (.const recName (lv :: d0.getAppFn.constLevels!)) (d0.getAppArgs ++ mots ++ mins)
  -- a motive over the indices and the values of an auxiliary type
  let auxMotive (ps : Array Expr) (b : Nat) (body : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
    let db := imp (auxAt ps b)
    forallTelescope (← inferType db) fun is _ => withLocalDeclD `c (mkAppN db is) fun c => do
      mkLambdaFVars (is.push c) (← body is c)
  -- encoding the values of the auxiliary types, by the recursors of their types
  for u in order do
    for k in [0:u.size] do
      let a := u[k]!
      let (encTy, encVal) ← forallBoundedTelescope ind.type (some np) fun ps _ => do
        let g ← gen ps
        let FAt (b : Nat) (is : Array Expr) : MetaM Expr := do return fam g (← sAux ps b is)
        let mots ← u.mapM fun b => auxMotive ps b fun is _ => FAt b is
        let recC ← unitRec ps u k s mots (fun b is _ => FAt b is) fun j fs kis selfIdx ihs => do
          let fams := (Array.range recPos[j]!.size).map fun i =>
            let t := recTy[j]![i]!
            let f := fs[recPos[j]![i]!]!
            if t < nt then f
            else if selfIdx.contains i then ihs[selfIdx.idxOf i]!
            else encAt ps (t - nt) kis[i]! f
          return nodeWith ps j (← labelX ps j fs) fams
        let da := imp (auxAt ps a)
        forallTelescope (← inferType da) fun is _ => withLocalDeclD `c (mkAppN da is) fun c => do
          let xs := ps ++ is |>.push c
          return (← mkForallFVars xs (← FAt a is), ← mkLambdaFVars xs (mkAppN recC (is.push c)))
      addDef (encName auxRecs[a]!) lvls encTy encVal
  if na > 0 then
    -- decoding: the motive, the function for the nodes, the decoding
    let dmTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      let (S, _, _) ← mkS ps
      let g ← gen ps
      withLocalDeclD `s S fun sv => withLocalDeclD `x (fam g sv) fun x =>
        mkForallFVars (ps ++ #[sv, x]) (mkSort s)
    let dmVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      mkLambdaFVars ps (← mkM ps s fun t _ ivs _ => do
        if t < nt then return mkConst ``PUnit [s] else return imp (mkAppN (auxAt ps (t - nt)) ivs))
    addDef (decMName I0) lvls dmTy dmVal
    let dnVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      mkLambdaFVars ps (← mkNd ps s (decMAt ps) fun j _ _ _ _ args subs ihs => do
        if j < ncP then return mkConst ``PUnit.unit [s]
        return mkAppN (auxCtor ps j)
          (fillRec j args fun i => if recTy[j]![i]! < nt then subs[i]! else ihs[i]!))
    addDef (decNdName I0) lvls (← inferType dnVal) dnVal
    let decTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      let (S, _, _) ← mkS ps
      let g ← gen ps
      withLocalDeclD `s S fun sv => withLocalDeclD `x (fam g sv) fun x =>
        mkForallFVars (ps ++ #[sv, x]) (mkAppN (decMAt ps) #[sv, x])
    let decVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      let g ← gen ps
      mkLambdaFVars ps (mkAppN (.const ``ImplAux.Rose.recI [u, s]) (g ++ #[decMAt ps, decNdAt ps]))
    addDef (decName I0) lvls decTy decVal
    -- encoding a decoded tree gives the tree
    let mp (ps : Array Expr) : MetaM Expr := mkM ps Level.zero fun t sg ivs x => do
      if t < nt then return mkConst ``True
      let g ← gen ps
      return mkApp3 (.const ``Eq [s]) (fam g sg) (encAt ps (t - nt) ivs (decAt ps sg x)) x
    let edTy ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      let (S, _, _) ← mkS ps
      let g ← gen ps
      let M ← mp ps
      withLocalDeclD `s S fun sv => withLocalDeclD `x (fam g sv) fun x =>
        mkForallFVars (ps ++ #[sv, x]) (mkApp2 M sv x).headBeta
    let edVal ← forallBoundedTelescope ind.type (some np) fun ps _ => do
      let g ← gen ps
      let M ← mp ps
      let nd ← mkNd ps Level.zero M fun j x nj csK h0 args subs ihs => do
        if j < ncP then return mkConst ``True.intro
        let a := auxOf[j - ncP]!
        let X := subMk g (outN g nj) (nodeE g nj csK) h0
        let fieldsD := fillRec j args fun i =>
          if recTy[j]![i]! < nt then subs[i]! else decAt ps (inpN g nj i) subs[i]!
        let idxC ← ctorIdx ps j fieldsD
        let A := imp (mkAppN (auxAt ps a) idxC)
        let ctorD := mkAppN (auxCtor ps j) fieldsD
        let dX := decAt ps (outN g nj) X
        let D := recINode s g (decMAt ps) (decNdAt ps) nj csK (outN g nj) h0
        let FT := fam g (outN g nj)
        let encF := mkAppN (.const (encName auxRecs[a]!) lps) (ps ++ idxC)
        let step₁ := congrA A FT s s dX ctorD encF D
        let k := recPos[j]!.size
        let kis ← kidIdxX ps j x
        let auxPos := (Array.range k).filter fun i => nt ≤ recTy[j]![i]!
        let famsX := (Array.range k).map fun i =>
          if recTy[j]![i]! < nt then subs[i]!
          else encAt ps (recTy[j]![i]! - nt) kis[i]! (decAt ps (inpN g nj i) subs[i]!)
        let c ← chain FT (auxPos.map fun i => fam g (inpN g nj i))
          (fun zs => pure (nodeWith ps j x (setAt famsX auxPos zs)))
          (auxPos.map (famsX[·]!)) (auxPos.map (subs[·]!)) (auxPos.map (ihs[·]!))
        return transE s FT (mkApp encF dX) (mkApp encF ctorD) X step₁ c
      mkLambdaFVars ps (mkAppN (.const ``ImplAux.Rose.recI [u, Level.zero]) (g ++ #[M, nd]))
    addDecl <| .thmDecl { name := encDecName I0, levelParams := lvls, type := edTy, value := edVal }
  -- decoding an encoded value gives the value, by the recursors of the auxiliary types
  for u in order do
    for k in [0:u.size] do
      let a := u[k]!
      let (ty, val) ← forallBoundedTelescope ind.type (some np) fun ps _ => do
        let g ← gen ps
        let eqT (b : Nat) (is : Array Expr) (c : Expr) : MetaM Expr := do
          let db := imp (auxAt ps b)
          return mkApp3 (.const ``Eq [s]) (mkAppN db is) (decAt ps (← sAux ps b is) (encAt ps b is c)) c
        let mots ← u.mapM fun b => auxMotive ps b (eqT b)
        let recC ← unitRec ps u k Level.zero mots eqT fun j fs kis selfIdx ihs => do
          let b := auxOf[j - ncP]!
          let d := imp (auxAt ps b)
          let k' := recPos[j]!.size
          let fams ← famsOf ps j fs
          let x ← labelX ps j fs
          let nj ← labelN ps j x
          let X := nodeWith ps j x fams
          let csK := listOf (rose g[0]!) (fams.map (Expr.proj ``Subtype 0 ·))
          let auxPos := (Array.range k').filter fun i => nt ≤ recTy[j]![i]!
          let sigK ← (Array.range k').mapM fun i =>
            if recTy[j]![i]! < nt then pure (mkConst ``True) else sAux ps (recTy[j]![i]! - nt) kis[i]!
          let xOf (i : Nat) : Expr := decAt ps sigK[i]! fams[i]!
          let fieldsD := fillRec j fs fun i =>
            if recTy[j]![i]! < nt then fs[recPos[j]![i]!]! else xOf i
          let ctor := auxCtor ps j
          let idxC ← ctorIdx ps j fs
          let dT := mkAppN d idxC
          let D := recINode s g (decMAt ps) (decNdAt ps) nj csK (outN g nj) (.proj ``Subtype 1 X)
          let hOf (i : Nat) : Expr :=
            if selfIdx.contains i then ihs[selfIdx.idxOf i]!
            else decEncAt ps (recTy[j]![i]! - nt) kis[i]! fs[recPos[j]![i]!]!
          let posF := auxPos.map (recPos[j]![·]!)
          let tys ← posF.mapM fun p => inferType fs[p]!
          let ch ← chain dT tys (fun zs => pure (mkAppN ctor (setAt fs posF zs)))
            (auxPos.map xOf) (posF.map (fs[·]!)) (auxPos.map hOf)
          let lhs := decAt ps (← sAux ps b idxC) (encAt ps b idxC (mkAppN ctor fs))
          return transE s dT lhs (mkAppN ctor fieldsD) (mkAppN ctor fs) D ch
        let da := imp (auxAt ps a)
        forallTelescope (← inferType da) fun is _ => withLocalDeclD `c (mkAppN da is) fun c => do
          let xs := ps ++ is |>.push c
          return (← mkForallFVars xs (← eqT a is c), ← mkLambdaFVars xs (mkAppN recC (is.push c)))
      addDecl <| .thmDecl { name := decEncName auxRecs[a]!, levelParams := lvls, type := ty, value := val }
  -- the constructors
  for j in [0:ncP] do
    let c := ctors[j]!
    let ty := imp c.type
    let val ← forallBoundedTelescope ty (some (np + numFields j)) fun xs _ => do
      let ps := xs.extract 0 np
      let fs := xs.extract np xs.size
      mkLambdaFVars xs (nodeWith ps j (← labelX ps j fs) (← famsOf ps j fs))
    addDef (implName c.name) c.levelParams ty val
  -- the recursors: the motive by signature and the function for the nodes
  let recParts (ps motives mins : Array Expr) (v : Level) : MetaM (Expr × Expr) := do
    let g ← gen ps
    let M ← mkM ps v fun t sg ivs x => do
      if t < nt then return mkAppN motives[t]! (ivs.push x)
      return mkAppN motives[t]! (ivs.push (decAt ps sg x))
    let nd ← mkNd ps v M fun j x nj csK h0 args subs ihs => do
      let k := recPos[j]!.size
      let fields := fillRec j args fun i =>
        if recTy[j]![i]! < nt then subs[i]! else decAt ps (inpN g nj i) subs[i]!
      let val := mkAppN mins[j]! (fields ++ ihs)
      let auxPos := (Array.range k).filter fun i => nt ≤ recTy[j]![i]!
      let X := subMk g (outN g nj) (nodeE g nj csK) h0
      if j < ncP then
        if auxPos.isEmpty then return val
        -- the decoded fields encoded again are the children only by `EncDec`
        let t := shapes[j]!.2
        let body ← instantiateForall (imp (← ctorTyAt ps j)) fields
        let idx := body.getAppArgs.extract np body.getAppArgs.size
        let J := mkAppN (.const (implName Is[t]!) lps) (ps ++ idx)
        let Q ← withLocalDeclD `z J fun z => mkLambdaFVars #[z] (mkAppN motives[t]! (idx.push z))
        let ctorE := mkAppN (.const (implName ctorNames[j]!) lps) (ps ++ fields)
        let FT := fam g (outN g nj)
        let kis ← kidIdxX ps j x
        let famsX := (Array.range k).map fun i =>
          if recTy[j]![i]! < nt then subs[i]!
          else encAt ps (recTy[j]![i]! - nt) kis[i]! (decAt ps (inpN g nj i) subs[i]!)
        let eSub ← chain FT (auxPos.map fun i => fam g (inpN g nj i))
          (fun zs => pure (nodeWith ps j x (setAt famsX auxPos zs)))
          (auxPos.map (famsX[·]!)) (auxPos.map (subs[·]!))
          (auxPos.map fun i => encDecAt ps (inpN g nj i) subs[i]!)
        let e := congrA J (mkSort v) s (Level.succ v) ctorE X Q eSub
        return castE v (mkApp Q ctorE).headBeta (mkApp Q X).headBeta e val
      -- a constructor of an auxiliary type: the decoded node is the constructor by `recI_node`
      let a := auxOf[j - ncP]!
      let idxC ← ctorIdx ps j fields
      let A := imp (mkAppN (auxAt ps a) idxC)
      let B := mkAppN motives[nt + a]! idxC
      let ctorE := mkAppN (auxCtor ps j) fields
      let dX := decAt ps (outN g nj) X
      let D := recINode s g (decMAt ps) (decNdAt ps) nj csK (outN g nj) h0
      let symm := mkAppN (.const ``Eq.symm [s]) #[A, dX, ctorE, D]
      let e := congrA A (mkSort v) s (Level.succ v) ctorE dX B symm
      return castE v (mkApp B ctorE) (mkApp B dX) e val
    return (M, nd)
  -- as constants of the parameters, motives and minor premises: the equations mention them often
  let rc0 ← getConstInfo (mkRecName I0)
  if rc0.levelParams.length == lvls.length then throwError "a recursor into Prop only: {mkRecName I0}"
  let recLps := rc0.levelParams
  let (rmTy, rmVal, rnTy, rnVal) ← forallBoundedTelescope (imp rc0.type) (some (np + nm + nc)) fun pre _ => do
    let (M, nd) ← recParts (pre.extract 0 np) (pre.extract np (np + nm))
      (pre.extract (np + nm) (np + nm + nc)) (mkLevelParam recLps.head!)
    let mv ← mkLambdaFVars pre M
    let nv ← mkLambdaFVars pre nd
    return (← inferType mv, mv, ← inferType nv, nv)
  addDef (`ImplAux.RecM ++ I0) recLps rmTy rmVal
  addDef (`ImplAux.RecNd ++ I0) recLps rnTy rnVal
  let recPartsC (pre : Array Expr) (us : List Level) : Expr × Expr :=
    (mkAppN (.const (`ImplAux.RecM ++ I0) us) pre, mkAppN (.const (`ImplAux.RecNd ++ I0) us) pre)
  for t in [0:nt] do
    let jnd := inds[t]!
    let recName := mkRecName jnd.name
    let rc ← getConstInfo recName
    let rty := imp rc.type
    let us := rc.levelParams.map mkLevelParam
    if rc.levelParams.length == lvls.length then throwError "a recursor into Prop only: {recName}"
    let v := us.head!
    let nidx := jnd.numIndices
    let rval ← forallBoundedTelescope rty (some (np + nm + nc + nidx + 1)) fun xs _ => do
      let ps := xs.extract 0 np
      let is := xs.extract (np + nm + nc) (np + nm + nc + nidx)
      let major := xs[np + nm + nc + nidx]!
      let g ← gen ps
      let (M, nd) := recPartsC (xs.extract 0 (np + nm + nc)) us
      mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.recI [u, v]) (g ++ #[M, nd, ← sigAt ps t is, major]))
    addDef (implName recName) rc.levelParams rty rval
  for a in [0:na] do
    let R := auxRecs[a]!
    let rc ← getConstInfo R
    let rty := imp rc.type
    let us := rc.levelParams.map mkLevelParam
    let v := us.head!
    let nidx := auxNIdx[a]!
    let rval ← forallBoundedTelescope rty (some (np + nm + nc + nidx + 1)) fun xs _ => do
      let ps := xs.extract 0 np
      let motives := xs.extract np (np + nm)
      let is := xs.extract (np + nm + nc) (np + nm + nc + nidx)
      let c := xs[np + nm + nc + nidx]!
      let g ← gen ps
      let (M, nd) := recPartsC (xs.extract 0 (np + nm + nc)) us
      let sA ← sAux ps a is
      let A := imp (mkAppN (auxAt ps a) is)
      let B := mkAppN motives[nt + a]! is
      let dE := decAt ps sA (encAt ps a is c)
      let r := mkAppN (.const ``ImplAux.Rose.recI [u, v]) (g ++ #[M, nd, sA, encAt ps a is c])
      let e := congrA A (mkSort v) s (Level.succ v) dE c B (decEncAt ps a is c)
      mkLambdaFVars xs (castE v (mkApp B dE) (mkApp B c) e r)
    addDef (implName R) rc.levelParams rty rval
  -- how the recursors compute (after all of them, which the equations mention): by `recI_node`,
  -- and at fields of auxiliary types by taking the casts apart
  let recNames := inds.map (fun jnd => mkRecName jnd.name) ++ auxRecs
  for ri in [0:recNames.size] do
    let R := recNames[ri]!
    let isAux := nt ≤ ri
    let rty := imp (← getConstInfo R).type
    let .recInfo rv ← getConstInfo R | throwError "not a recursor: {R}"
    let us := rv.levelParams.map mkLevelParam
    let v := us.head!
    for (rule, ruleNo) in rv.rules.zipIdx do
      let (type, value) ← forallBoundedTelescope rty (some (np + nm + nc)) fun pre _ => do
        let ps := pre.extract 0 np
        let motives := pre.extract np (np + nm)
        let mins := pre.extract (np + nm) (np + nm + nc)
        let g ← gen ps
        -- by position: the constructor of a container can be that of two auxiliary types
        let j := if isAux then (auxCtorsOf (ri - nt))[ruleNo]! else ctorNames.idxOf rule.ctor
        forallTelescope (imp (← ctorTyAt ps j)) fun fs body => do
          let idx := body.getAppArgs.extract (if isAux then (auxAt ps (ri - nt)).getAppNumArgs else np)
            body.getAppArgs.size
          let G (vs : Array Expr) : Expr :=
            if j < ncP then mkAppN (.const (implName rule.ctor) lps) (ps ++ vs)
            else mkAppN (auxCtor ps j) vs
          let major := G fs
          let lhs := mkAppN (.const (implName R) us) (pre ++ idx |>.push major)
          let rhs := (imp (rule.rhs.instantiateLevelParams rv.levelParams us)).beta (pre ++ fs)
          let type ← mkForallFVars (pre ++ fs) (← mkEq lhs rhs)
          let recVal := (← instantiateValueLevelParams (← getConstInfo (implName R)) us).beta
            (pre ++ idx |>.push major)
          let recIApp := if isAux then recVal.appArg! else recVal
          let rargs := recIApp.getAppArgs   -- N S ar out inp M nd s t
          let (M, nd, sg) := (rargs[5]!, rargs[6]!, rargs[7]!)
          let x ← labelX ps j fs
          let nj ← labelN ps j x
          let fams ← famsOf ps j fs
          let X := nodeWith ps j x fams
          let csK := listOf (rose g[0]!) (fams.map (Expr.proj ``Subtype 0 ·))
          let h := Expr.proj ``Subtype 1 X
          let node₀ := recINode v g M nd nj csK sg h
          let k := recPos[j]!.size
          let auxPos := (Array.range k).filter fun i => nt ≤ recTy[j]![i]!
          if !isAux && auxPos.isEmpty then
            return (type, ← mkLambdaFVars (pre ++ fs) node₀)
          let (Q, T) ← if isAux then
              pure (mkAppN motives[ri]! idx, imp (mkAppN (auxAt ps (ri - nt)) idx))
            else do
              let J := mkAppN (.const (implName Is[ri]!) lps) (ps ++ idx)
              let Q ← withLocalDeclD `z J fun z => mkLambdaFVars #[z] (mkAppN motives[ri]! (idx.push z))
              pure (Q, J)
          let lT ← getLevel T
          let bOf (i : Nat) : Nat := recTy[j]![i]! - nt
          let fOf (i : Nat) : Expr := fs[recPos[j]![i]!]!
          let kis ← kidIdxF ps j fs
          let sigK ← (Array.range k).mapM fun i =>
            if recTy[j]![i]! < nt then pure (mkConst ``True) else sAux ps (bOf i) kis[i]!
          let xOf (i : Nat) : Expr := decAt ps sigK[i]! (encAt ps (bOf i) kis[i]! (fOf i))
          let ihOf (i : Nat) : Expr :=
            mkAppN (.const ``ImplAux.Rose.recI [u, v]) (g ++ #[M, nd, sigK[i]!, encAt ps (bOf i) kis[i]! (fOf i)])
          let hOf (i : Nat) : Expr := decEncAt ps (bOf i) kis[i]! (fOf i)
          let rhsArgs := rhs.getAppArgs
          let ihsR := rhsArgs.extract (numFields j) rhsArgs.size
          let fieldsX := fillRec j fs fun i => if nt ≤ recTy[j]![i]! then xOf i else fOf i
          let ihsX := Id.run do
            let mut out := ihsR
            for i in auxPos do out := out.set! i (ihOf i)
            return out
          let Rt := (mkApp Q major).headBeta
          -- `Q (G vals) = Rt`, replacing the fields at the positions from the `m`-th on
          let eAt (vals : Array Expr) (m : Nat) : MetaM Expr := do
            let rem := auxPos.extract m auxPos.size
            let posR := rem.map (recPos[j]![·]!)
            let tys ← posR.mapM fun p => inferType fs[p]!
            let pf ← chain T tys (fun zs => pure (G (setAt vals posR zs)))
              (posR.map (vals[·]!)) (posR.map (fs[·]!)) (rem.map hOf)
            return congrA T (mkSort v) lT (Level.succ v) (G vals) major Q pf
          let castAt (vals ihv : Array Expr) (e : Expr) : Expr :=
            castE v (mkApp Q (G vals)).headBeta Rt e (mkAppN mins[j]! (vals ++ ihv))
          let e₀ ← eAt fieldsX 0
          let cur₀ := castAt fieldsX ihsX e₀
          -- from the left side to `cur₀`
          let mut pf := node₀
          if isAux then
            let a := ri - nt
            let A := T
            let B := Q
            let ctorX := G fieldsX
            let dX := decAt ps (outN g nj) X
            let D := recINode s g (decMAt ps) (decNdAt ps) nj csK (outN g nj) h
            let e₂ := congrA A (mkSort v) s (Level.succ v) ctorX dX B
              (mkAppN (.const ``Eq.symm [s]) #[A, dX, ctorX, D])
            let dE := decAt ps (← sAux ps a idx) (encAt ps a idx major)
            let e₁ := congrA A (mkSort v) s (Level.succ v) dE major B (decEncAt ps a idx major)
            let vX := mkAppN mins[j]! (fieldsX ++ ihsX)
            let α' := mkApp B ctorX
            let αc := mkApp B dE
            let c₁ := mkAppN (.const ``cast [v]) #[αc, Rt, e₁]
            let mid := castE v α' αc e₂ vX
            let s₁ := congrA αc Rt v v recIApp mid c₁ node₀
            let s₂ := mkAppN (.const ``ImplAux.Rose.cast_cast [v]) #[α', αc, Rt, e₂, e₁, vX]
            pf := transE v Rt lhs (mkApp c₁ mid) cur₀ s₁ s₂
          let mut vals := fieldsX
          let mut ihv := ihsX
          let mut cur := cur₀
          let mut e := e₀
          for m in [0:auxPos.size] do
            let i := auxPos[m]!
            let p := recPos[j]![i]!
            let b := bOf i
            let A := imp (mkAppN (auxAt ps b) kis[i]!)
            let Bm := mkAppN motives[nt + b]! kis[i]!
            let valsN := vals.set! p fs[p]!
            let cb := castE v (mkApp Bm (xOf i)) (mkApp Bm fs[p]!)
              (congrA A (mkSort v) s (Level.succ v) (xOf i) fs[p]! Bm (hOf i)) (ihOf i)
            let ihvN := ihv.set! i cb
            let e' ← eAt valsN (m + 1)
            let vs := vals
            let iv := ihv
            let Tm ← withLocalDeclD `z A fun z => do
              mkLambdaFVars #[z] (mkApp Q (G (vs.set! p z))).headBeta
            let F ← withLocalDeclD `z A fun z => withLocalDeclD `w (mkApp Bm z) fun w => do
              mkLambdaFVars #[z, w] (mkAppN mins[j]! (vs.set! p z ++ iv.set! i w))
            let step := mkAppN (.const ``ImplAux.Rose.cast_arg [s, v, v])
              #[A, Bm, Tm, Rt, F, xOf i, fs[p]!, hOf i, ihOf i, e, e']
            let next := castAt valsN ihvN e'
            pf := transE v Rt lhs cur next pf step
            vals := valsN
            ihv := ihvN
            cur := next
            e := e'
          return (type, ← mkLambdaFVars (pre ++ fs) pf)
      let name := if isAux then `ImplAux.Iota ++ R ++ rule.ctor else iotaName rule.ctor
      addDecl <| .thmDecl { name, levelParams := rv.levelParams, type, value }

/-! Inductive predicates -/

/-- Is `I` an inductive predicate that eliminates into `Prop` only? -/
def isIndPred (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.all.length != 1 || ind.isNested then return false
  let some (.recInfo rv) := (← getEnv).find? (mkRecName I) | return false
  if rv.levelParams.length != ind.levelParams.length then return false
  forallTelescopeReducing ind.type fun _ r => return r.isProp

/-- Is this the type of a recursive argument, `∀ ys, I ps t`? -/
def isRecArg (I : Name) (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun _ b => return b.getAppFn.isConstOf I

def indices (np : Nat) (e : Expr) : Array Expr :=
  e.getAppArgs.extract np e.getAppNumArgs

/-- For the type of a constructor at given parameters, and a predicate `P` on the indices: the
    arguments, with every recursive one `∀ ys, I ps t` replaced by `ih : ∀ ys, P t`. The
    continuation gets the binders, for every recursive argument the pair of it and its
    replacement, and the indices of the result. -/
partial def withCtorArgs {α} [Inhabited α] (I : Name) (np : Nat) (ctorTy P : Expr)
    (k : Array Expr → Array (Expr × Expr) → Array Expr → MetaM α) : MetaM α :=
  forallTelescope ctorTy fun args res =>
    let rec go (i : Nat) (bs : Array Expr) (rs : Array (Expr × Expr)) : MetaM α := do
      if h : i < args.size then
        let a := args[i]
        let ty ← inferType a
        if ← isRecArg I ty then
          let ty' ← forallTelescope ty fun ys b =>
            mkForallFVars ys (mkAppN P (indices np b)).headBeta
          withLocalDeclD ((← a.fvarId!.getUserName).appendAfter "_ih") ty' fun ih =>
            go (i + 1) (bs.push ih) (rs.push (a, ih))
        else go (i + 1) (bs.push a) rs
      else k bs rs (indices np res)
    go 0 #[] #[]

/-- The closure condition of a constructor, for `P`. -/
def minorTy (I : Name) (np : Nat) (ctorTy P : Expr) : MetaM Expr :=
  withCtorArgs I np ctorTy P fun bs _ idx => mkForallFVars bs (mkAppN P idx).headBeta

partial def withMinors {α} [Inhabited α] (I : Name) (np : Nat) (ps : Array Expr)
    (ctors : List ConstantInfo) (P : Expr) (k : Array Expr → MetaM α)
    (acc : Array Expr := #[]) : MetaM α :=
  match ctors with
  | [] => k acc
  | c :: cs => do
    let ty ← minorTy I np (← instantiateForall c.type ps) P
    withLocalDeclD (Name.mkSimple c.name.getString!) ty fun m =>
      withMinors I np ps cs P k (acc.push m)

/-- The implementation of an inductive predicate. -/
def implIndPred (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let ni := ind.numIndices
  let lvls := ind.levelParams
  let us := lvls.map mkLevelParam
  let ctors ← ind.ctors.mapM getConstInfo
  let nc := ctors.length
  let recName := mkRecName I
  let names : NameSet := ind.ctors.foldl (·.insert ·) (({} : NameSet).insert I |>.insert recName)
  let imp := toImpl names
  let prop := mkSort Level.zero
  -- the type of predicates on the indices, at given parameters
  let predTy (ps : Array Expr) : MetaM Expr := do
    forallTelescopeReducing (← instantiateForall ind.type ps) fun is _ => mkForallFVars is prop
  -- the type: `fun ps is => ∀ P, closed P → P is`
  let tyVal ← forallTelescopeReducing ind.type fun xs _ => do
    let ps := xs.extract 0 np
    let is := xs.extract np xs.size
    withLocalDeclD `P (← predTy ps) fun P =>
      withMinors I np ps ctors P fun ms => do
        mkLambdaFVars xs (← mkForallFVars (#[P] ++ ms) (mkAppN P is))
  addDef (implName I) lvls ind.type tyVal
  -- the constructors: `fun ps args P ms => mⱼ args'`, a recursive argument `h` at `P`
  for j in [0:nc] do
    let c := ctors[j]!
    let ty := imp c.type
    let .ctorInfo cv := c | throwError "not a constructor: {c.name}"
    let val ← forallBoundedTelescope ty (some (np + cv.numFields)) fun xs _ => do
      let ps := xs.extract 0 np
      let args := xs.extract np xs.size
      withLocalDeclD `P (← predTy ps) fun P =>
        withMinors I np ps ctors P fun ms => do
          let args' ← args.mapM fun a => do
            let aty ← inferType a
            if ← isRecArg (implName I) aty then
              forallTelescope aty fun ys _ =>
                mkLambdaFVars ys (mkAppN (mkAppN a ys) (#[P] ++ ms))
            else pure a
          mkLambdaFVars (xs ++ #[P] ++ ms) (mkAppN ms[j]! args')
    addDef (implName c.name) c.levelParams ty val
  -- `rec`: the predicate `Q is := ∃ h : I ps is, motive is h`, encoded, is closed
  let rc ← getConstInfo recName
  let rty := imp rc.type
  let rval ← forallBoundedTelescope rty (some (np + 1 + nc + ni + 1)) fun xs _ => do
    let ps := xs.extract 0 np
    let motive := xs[np]!
    let mins := xs.extract (np + 1) (np + 1 + nc)
    let is := xs.extract (np + 1 + nc) (np + 1 + nc + ni)
    let t := xs[np + 1 + nc + ni]!
    let Ic := mkAppN (.const (implName I) us) ps
    -- `(h : I ps js) → motive js h → q`
    let contTy (js : Array Expr) (q : Expr) : MetaM Expr :=
      withLocalDeclD `h (mkAppN Ic js) fun h => do
        mkForallFVars #[h] (← mkArrow (mkAppN motive (js.push h)) q)
    -- `fun (h : I ps js) (mh : motive js h) => h` or `mh`
    let sel (js : Array Expr) (first : Bool) : MetaM Expr :=
      withLocalDeclD `h (mkAppN Ic js) fun h =>
        withLocalDeclD `mh (mkAppN motive (js.push h)) fun mh =>
          mkLambdaFVars #[h, mh] (if first then h else mh)
    let Q ← forallTelescopeReducing (← instantiateForall ind.type ps) fun js _ =>
      withLocalDeclD `q prop fun q => do
        mkLambdaFVars js (← mkForallFVars #[q] (← mkArrow (← contTy js q) q))
    let mut cases := #[]
    for j in [0:nc] do
      let c := ctors[j]!
      let case ← withCtorArgs I np (← instantiateForall c.type ps) Q fun bs rs idx => do
        -- from `ih : ∀ ys, Q t`: the proof `∀ ys, I ps t`, and the motive at it
        let mut subst : Array (Expr × Expr) := #[]
        let mut mhs := #[]
        for (a, ih) in rs do
          let aty ← inferType a
          let hk ← forallTelescope aty fun ys b => do
            let js := indices np b
            mkLambdaFVars ys (mkAppN (mkAppN ih ys) #[mkAppN Ic js, ← sel js true])
          let mk ← forallTelescope aty fun ys b => do
            let js := indices np b
            let h := (mkAppN hk ys).headBeta
            mkLambdaFVars ys
              (mkAppN (mkAppN ih ys) #[mkAppN motive (js.push h), ← sel js false])
          subst := subst.push (ih, hk)
          mhs := mhs.push mk
        let args := bs.map fun b =>
          match subst.find? (·.1 == b) with
          | some (_, hk) => hk
          | none => b
        withLocalDeclD `q prop fun q => do
          withLocalDeclD `k (← contTy idx q) fun k => do
            let pf := mkAppN (.const (implName c.name) us) (ps ++ args)
            let mh := mkAppN mins[j]! (args ++ mhs)
            mkLambdaFVars (bs ++ #[q, k]) (mkAppN k #[pf, mh])
      cases := cases.push case
    mkLambdaFVars xs
      (mkAppN t (#[Q] ++ cases ++ #[mkAppN motive (is.push t), ← sel is false]))
  addDef (implName recName) rc.levelParams rty rval

/-! Families in `Prop` with one constructor whose fields are proofs: they eliminate into every
    universe, like `Eq` (`Presieve.singleton`, `AddCircle.EndpointIdent`) -/

/-- Is `I` such a family, with indices (without them it is `isPropSingle`)? -/
def isEqLike (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  -- `Eq` is there as it is: the implementations here are made from it
  if I == ``Eq then return false
  if ind.numIndices == 0 || ind.isRec || ind.ctors.length != 1 || ind.all.length != 1 ||
      ind.isNested || ind.isUnsafe then return false
  let some (.recInfo rv) := (← getEnv).find? (mkRecName I) | return false
  if rv.levelParams.length == ind.levelParams.length then return false
  let ctor ← getConstInfo ind.ctors.head!
  forallTelescopeReducing ind.type fun xs r => do
    if !r.isProp then return false
    let ps := xs.extract 0 ind.numParams
    forallTelescope (← instantiateForall ctor.type ps) fun fs _ =>
      fs.allM fun f => do isProp (← inferType f)

/-- Its implementation. The type and the constructor as for an inductive predicate:
    `fun ps is => ∀ P, (∀ fs, P idx(fs)) → P is` and `fun ps fs P m => m fs`. The recursor
    takes the fields from the proof `t` (they are proofs), and from `t` also the equation of the
    indices `idx(fs)` of the constructor with the given ones `is`, both packed into one value
    (nested `PSigma`); the minor premise at the fields is carried along it (`Eq.ndrec`). That the
    constructor at the fields is `t` is proof irrelevance. -/
def implEqLike (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let ni := ind.numIndices
  let lvls := ind.levelParams
  let us := lvls.map mkLevelParam
  let ctorName := ind.ctors.head!
  let ctor ← getConstInfo ctorName
  let .ctorInfo cv := ctor | throwError "not a constructor: {ctorName}"
  let recName := mkRecName I
  let names : NameSet := (({} : NameSet).insert I).insert ctorName |>.insert recName
  let imp := toImpl names
  let prop := mkSort Level.zero
  -- the type of predicates on the indices, at given parameters
  let predTy (ps : Array Expr) : MetaM Expr := do
    forallTelescopeReducing (← instantiateForall ind.type ps) fun is _ => mkForallFVars is prop
  -- `∀ fs, P idx(fs)`
  let minorTy (ps : Array Expr) (P : Expr) : MetaM Expr := do
    forallTelescope (← instantiateForall ctor.type ps) fun fs res =>
      mkForallFVars fs (mkAppN P (indices np res))
  let tyVal ← forallTelescopeReducing ind.type fun xs _ => do
    let ps := xs.extract 0 np
    let is := xs.extract np xs.size
    withLocalDeclD `P (← predTy ps) fun P => do
      withLocalDeclD `m (← minorTy ps P) fun m => do
        mkLambdaFVars xs (← mkForallFVars #[P, m] (mkAppN P is))
  addDef (implName I) lvls ind.type tyVal
  let cty := imp ctor.type
  let cval ← forallBoundedTelescope cty (some (np + cv.numFields)) fun xs _ => do
    let ps := xs.extract 0 np
    let fs := xs.extract np xs.size
    withLocalDeclD `P (← predTy ps) fun P => do
      withLocalDeclD `m (← minorTy ps P) fun m =>
        mkLambdaFVars (xs ++ #[P, m]) (mkAppN m fs)
  addDef (implName ctorName) lvls cty cval
  let rc ← getConstInfo recName
  let rty := imp rc.type
  let rval ← forallBoundedTelescope rty (some (np + 2 + ni + 1)) fun xs _ => do
    let ps := xs.extract 0 np
    let motive := xs[np]!
    let minor := xs[np + 1]!
    -- the indices `xs[np + 2 : np + 2 + ni]` are those of the type of `t`
    let t := xs[np + 2 + ni]!
    let Ic := mkAppN (.const (implName I) us) ps
    let idxTy ← instantiateForall ind.type ps
    -- the indices packed: their type, and `fun js => pack js`
    let (packT, packL) ← forallTelescopeReducing idxTy fun js _ => do
      let n := js.size
      let mut ty ← inferType js[n - 1]!
      let mut val := js[n - 1]!
      for k' in [0:n - 1] do
        let k := n - 2 - k'
        let T ← inferType js[k]!
        let β ← mkLambdaFVars #[js[k]!] ty
        val ← mkAppOptM ``PSigma.mk #[some T, some β, some js[k]!, some val]
        ty ← mkAppOptM ``PSigma #[some T, some β]
      return (ty, ← mkLambdaFVars js val)
    let pack (vs : Array Expr) : Expr := packL.beta vs
    let unpack (v : Expr) : MetaM (Array Expr) := do
      let mut acc := #[]
      let mut y := v
      for _ in [0:ni - 1] do
        acc := acc.push (← mkAppM ``PSigma.fst #[y])
        y ← mkAppM ``PSigma.snd #[y]
      return acc.push y
    -- the fields, from `t`
    let ctorTy ← instantiateForall ctor.type ps
    let (projs, idxP) ← forallTelescope ctorTy fun fs res => do
      let mut projs : Array Expr := #[]
      for i in [0:fs.size] do
        let A := (← inferType fs[i]!).replaceFVars (fs.extract 0 i) projs
        let Pk ← forallTelescopeReducing idxTy fun js _ => mkLambdaFVars js A
        let k ← mkLambdaFVars fs fs[i]!
        projs := projs.push (mkAppN t #[Pk, k])
      return (projs, (indices np res).map (·.replaceFVars fs projs))
    -- `pack idx(fs) = pack is`, from `t`
    let Pe ← forallTelescopeReducing idxTy fun js _ => do
      mkLambdaFVars js (← mkEq (pack idxP) (pack js))
    let me ← forallTelescope ctorTy fun fs _ => do
      mkLambdaFVars fs (← mkEqRefl (pack idxP))
    let e := mkAppN t #[Pe, me]
    -- `M x := ∀ h : I ps (unpack x), motive (unpack x) h`
    let M ← withLocalDeclD `x packT fun x => do
      let ux ← unpack x
      withLocalDeclD `h (mkAppN Ic ux) fun h => do
        mkLambdaFVars #[x] (← mkForallFVars #[h] (mkAppN motive (ux.push h)))
    let m0 ← withLocalDeclD `h (mkAppN Ic idxP) fun h => do
      mkLambdaFVars #[h] (mkAppN minor projs)
    mkLambdaFVars xs (mkApp (← mkEqNDRec M m0 e) t)
  addDef (implName recName) rc.levelParams rty rval

/-! Statements without type classes -/

def numeral : Nat → Expr
  | 0 => mkConst ``Nat.zero
  | k + 1 => mkApp (mkConst ``Nat.succ) (numeral k)

/-- The statement with the operations of `Nat` as plain constants. Whether it is the same
    statement is for the kernel to check. -/
def wrapType (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let nat (t : Expr) := t.isConstOf ``Nat
    let a := e.getAppArgs
    let bin (c : Name) (x y : Expr) : TransformStep := .done (mkApp2 (mkConst c) x y)
    if let .lit (.natVal k) := e then
      if k ≤ 32 then return .done (numeral k)
    if e.isAppOfArity ``OfNat.ofNat 3 && nat a[0]! then return .done a[1]!
    if e.isAppOfArity ``HAdd.hAdd 6 && nat a[0]! && nat a[1]! then
      return bin ``Port.nadd a[4]! a[5]!
    if e.isAppOfArity ``HMul.hMul 6 && nat a[0]! && nat a[1]! then
      return bin ``Port.nmul a[4]! a[5]!
    if e.isAppOfArity ``HSub.hSub 6 && nat a[0]! && nat a[1]! then
      return bin ``Port.nsub a[4]! a[5]!
    if e.isAppOfArity ``HPow.hPow 6 && nat a[0]! && nat a[1]! then
      return bin ``Port.npow a[4]! a[5]!
    if e.isAppOfArity ``Min.min 4 && nat a[0]! then return bin ``Port.nmin a[2]! a[3]!
    if e.isAppOfArity ``Max.max 4 && nat a[0]! then return bin ``Port.nmax a[2]! a[3]!
    if e.isAppOfArity ``Nat.add 2 then return bin ``Port.nadd a[0]! a[1]!
    if e.isAppOfArity ``Nat.mul 2 then return bin ``Port.nmul a[0]! a[1]!
    if e.isAppOfArity ``Nat.sub 2 then return bin ``Port.nsub a[0]! a[1]!
    if e.isAppOfArity ``Nat.pow 2 then return bin ``Port.npow a[0]! a[1]!
    if e.isAppOfArity ``Nat.le 2 then return bin ``Port.nle a[0]! a[1]!
    if e.isAppOfArity ``Nat.lt 2 then return bin ``Port.nlt a[0]! a[1]!
    if e.isAppOfArity ``Nat.pred 1 then return .done (mkApp (mkConst ``Port.npred) a[0]!)
    -- `a ∣ b` is `∃ c, b = a * c`
    if e.isAppOfArity ``Dvd.dvd 4 && nat a[0]! then
      let natT := mkConst ``Nat
      let p ← withLocalDeclD `c natT fun c => do
        let eq := mkApp3 (mkConst ``Eq [Level.one]) natT a[3]! (mkApp2 (mkConst ``Port.nmul) a[2]! c)
        mkLambdaFVars #[c] eq
      return .done (mkApp2 (mkConst ``Exists [Level.one]) natT p)
    if e.isAppOfArity ``LE.le 4 && nat a[0]! then return bin ``Port.nle a[2]! a[3]!
    if e.isAppOfArity ``LT.lt 4 && nat a[0]! then return bin ``Port.nlt a[2]! a[3]!
    if e.isAppOfArity ``GE.ge 4 && nat a[0]! then return bin ``Port.nle a[3]! a[2]!
    if e.isAppOfArity ``GT.gt 4 && nat a[0]! then return bin ``Port.nlt a[3]! a[2]!
    if e.isAppOfArity ``Not 1 then return .done (← mkArrow a[0]! (mkConst ``False))
    if e.isAppOfArity ``Ne 3 then
      let eq := mkApp3 (mkConst ``Eq e.getAppFn.constLevels!) a[0]! a[1]! a[2]!
      return .done (← mkArrow eq (mkConst ``False))
    return .done e)

/-- The theorems that determine the constants of `Ops.lean`. -/
def opLemmas : List (Name × List Name) :=
  [(``Port.nadd, [``Port.nadd_zero, ``Port.nadd_succ]),
   (``Port.nmul, [``Port.nmul_zero, ``Port.nmul_succ]),
   (``Port.npred, [``Port.npred_zero, ``Port.npred_succ]),
   (``Port.nsub, [``Port.nsub_zero, ``Port.nsub_succ]),
   (``Port.nle, [``Port.nle_refl, ``Port.nle_step, ``Port.nle_zero, ``Port.nle_succ]),
   (``Port.nlt, [``Port.nlt_dest, ``Port.nlt_intro]),
   (``Port.npow, [``Port.npow_zero, ``Port.npow_succ]),
   (``Port.nmin, [``Port.nmin_left, ``Port.nmin_right]),
   (``Port.nmax, [``Port.nmax_left, ``Port.nmax_right])]

/-- A theorem restated for porting, if its statement changes by that: `Port.n`. -/
def wrapRoot (n : Name) : MetaM Name := do
  let .thmInfo ci ← getConstInfo n | return n
  let ty ← wrapType ci.type
  if ty == ci.type then return n
  let name := `Port ++ n
  if (← getEnv).contains name then return name
  let env ← getEnv
  try
    addDecl <| .thmDecl
      { name, levelParams := ci.levelParams, type := ty,
        value := mkConst n (ci.levelParams.map mkLevelParam) }
    return name
  catch e =>
    setEnv env
    logWarning m!"{n} is not restated: {e.toMessageData}"
    return n

/-- The theorems for the constants of `Ops.lean` that the statements of `roots` use. -/
def opRoots (roots : List Name) : MetaM (List Name) := do
  let mut names := roots
  let mut ops : List Name := []
  let mut changed := true
  while changed do
    changed := false
    for n in names do
      let ci ← getConstInfo n
      for (op, lemmas) in opLemmas do
        if !ops.contains op && ci.type.getUsedConstants.contains op then
          ops := op :: ops
          names := names ++ lemmas
          changed := true
  return names.drop roots.length

/-- Restate the theorems among `roots`, and generate what is missing for what they depend on;
    the names to export. -/
def prepare (roots : List Name) : MetaM (List Name) := do
  let roots ← roots.mapM wrapRoot
  let roots := roots ++ (← opRoots roots)
  let c := cone (← getEnv) roots
  for n in c.toList do
    unless (← getEnv).contains (implName n) do
      if primitives.contains n then
        primitiveEqs n
      else if ← isPropStructure n then
        implPropStructure n
      else if ← isPropSingle n then
        let env ← getEnv
        try implPropSingle n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isEqLike n then
        let env ← getEnv
        try implEqLike n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isIndPred n then
        let env ← getEnv
        try implIndPred n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isSumType n then
        let env ← getEnv
        try implSumType n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isFamily n then
        let env ← getEnv
        try implFamily n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isLinearRec n then
        let env ← getEnv
        try implLinearRec n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
  let env ← getEnv
  let impls := env.constants.fold (init := []) fun acc n _ =>
    if (`Impl).isPrefixOf n || (`ImplAux).isPrefixOf n then n :: acc else acc
  return impls ++ roots

end ImplGen

syntax "#port_dump " str ident* : command

elab_rules : command
  | `(#port_dump $path:str $ids:ident*) => do
    let roots ← ids.toList.mapM fun (id : TSyntax `ident) =>
      liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
    let names ← liftTermElabM <| ImplGen.prepare roots
    dumpTo (← getEnv) path.getString names

/-- `#restate T₁ T₂ …` declares, for every theorem `Tᵢ` whose statement uses the operations of
    `Nat` through type classes, the theorem `Port.Tᵢ` with the statement over the plain
    constants of `Ops.lean`, proved by `Tᵢ`. In a module of its own, these are the targets of
    porting (`Targets.lean`). -/
syntax "#restate " ident* : command

elab_rules : command
  | `(#restate $ids:ident*) => do
    for id in ids do
      let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
      discard <| liftTermElabM <| ImplGen.wrapRoot n

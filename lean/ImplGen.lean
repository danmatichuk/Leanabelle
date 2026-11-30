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

* for a nested type like `Lean.Syntax`: not a proposition, no indices, in `Type u`, nested only
  in that a constructor may have one field `Array I` or `List I` of children: the type as
  `ImplAux.Rose L N` (`ImplRose.lean`, trees by their height, one encoding for each), the
  constructors without children as leaves, the others as nodes; `rec` by `ImplAux.Rose.rec`,
  the recursors of the array and the list by projection and `List.rec`. The equations of the
  recursors are stated with the implementations; all hold by `rfl` except at a constructor with
  children, which holds by `ImplAux.Rose.rec_node`.

* for an inductive type with a constructor that has several recursive fields, like
  `Lean.ParserDescr` and `Std.Format`: not a proposition, no indices, not nested, in `Type u`,
  the recursive fields of the type itself (not under binders): the type as the trees of
  `ImplAux.Rose` in which every node has as many children as its constructor has recursive
  fields (`ImplAux.Rose.Sub`). Every constructor is a node, labelled with its number and its
  other fields; the children are the recursive fields. `rec` by `ImplAux.Rose.recW`, which takes
  the list of children apart by its length; its equations hold by `ImplAux.Rose.recW_node`.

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
        let mut ihs := #[]
        for f in fs do
          if (← inferType f).getAppFn.isConstOf I then ihs := ihs.push (recAt f)
        let lhs := recAt (mkAppN (.const c cus) (ps ++ fs))
        let rhs := mkAppN mins[j]! (fs ++ ihs)
        let type ← mkForallFVars (pre ++ fs) (← mkEq lhs rhs)
        let value ← mkLambdaFVars (pre ++ fs) (← mkEqRefl lhs)
        return (type, value)
    addDecl <| .thmDecl { name := iotaName c, levelParams := rc.levelParams, type, value }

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

/-! Nested types: trees with a list of children (`ImplRose.lean`) -/

/-- Whether `d` is `Array (I ..)` (`some true`) or `List (I ..)` (`some false`). -/
def childKind (I : Name) (d : Expr) : Option Bool :=
  if d.isAppOfArity ``Array 1 && d.appArg!.getAppFn.isConstOf I then some true
  else if d.isAppOfArity ``List 1 && d.appArg!.getAppFn.isConstOf I then some false
  else none

/-- The fields of a constructor at given parameters, and the position of the field that holds the
    children (an array or a list of the type itself), with its kind. Other fields must not refer
    to the type, and later fields must not depend on that one. -/
partial def withNestedFields {α} [Inhabited α] (I : Name) (ctorTy : Expr)
    (k : Array Expr → Option (Nat × Bool) → MetaM α) : MetaM α :=
  let rec go (ty : Expr) (fs : Array Expr) (p : Option (Nat × Bool)) : MetaM α := do
    match ty with
    | .forallE n d b bi =>
      let ck := childKind I d
      if ck.isSome && p.isSome then throwError "more than one field with children"
      if ck.isNone && (d.find? (·.isConstOf I)).isSome then
        throwError "a recursive occurrence that is not an array or a list of children"
      if let some (q, _) := p then
        if d.containsFVar fs[q]!.fvarId! then throwError "a field depends on the children"
      withLocalDecl n bi d fun x =>
        go (b.instantiate1 x) (fs.push x) (match ck with | some a => some (fs.size, a) | none => p)
    | _ => k fs p
  go ctorTy #[] none

/-- Is `I` a nested type of this kind: not a proposition, no indices, not mutual, nested only
    through `Array I` and `List I` (one field of a constructor at most), in `Type u`? -/
def isNestedTree (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.numIndices != 0 || !ind.isNested || ind.all.length != 1 || ind.isUnsafe then return false
  forallTelescope ind.type fun ps r => do
    let .sort (.succ _) := r | return false
    try
      for c in ind.ctors do
        let ci ← getConstInfo c
        withNestedFields I (← instantiateForall ci.type ps) fun _ _ => pure ()
      return true
    catch _ => return false

/-- The implementation of a nested type of this kind, by `ImplAux.Rose L N`: `L` is the sum of
    the fields of the constructors without children, `N` that of the other fields of the
    constructors with children. `rec` is `ImplAux.Rose.rec`, the recursors for the arrays and
    lists by `List.rec` and `rec`. The equations of the recursors hold by `rfl`, except at the
    constructors with children: there by `ImplAux.Rose.rec_node`. -/
def implNested (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let lvls := ind.levelParams
  let ctors ← ind.ctors.toArray.mapM getConstInfo
  let nc := ctors.size
  let recName := mkRecName I
  let auxRecs := (Array.range ind.numNested).map fun i => I.str s!"rec_{i + 1}"
  let names : NameSet := ind.ctors.foldl (·.insert ·)
    (auxRecs.foldl (·.insert ·) (({} : NameSet).insert I |>.insert recName))
  let imp := toImpl names
  let s ← forallTelescope ind.type fun _ r => return r.sortLevel!
  let .succ u := s | throwError "not in Type u: {I}"
  let lift (F : Expr) : MetaM Expr := do return mkApp (.const ``PULift [s, ← getLevel F]) F
  let up (L x : Expr) : Expr := mkApp2 (.const ``PULift.up L.getAppFn.constLevels!) L.appArg! x
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let dpair (sel : Expr) := mkApp2 (.const ``ImplAux.DPair [Level.one, s]) nat sel
  let dmk (sel n x : Expr) := mkApp4 (.const ``ImplAux.DPair.mk [Level.one, s]) nat sel n x
  let childPos ← forallTelescope ind.type fun ps _ =>
    ctors.mapM fun c => do withNestedFields I (← instantiateForall c.type ps) fun _ p => pure p
  let leafIdx := (Array.range nc).filter fun j => childPos[j]!.isNone
  let nodeIdx := (Array.range nc).filter fun j => childPos[j]!.isSome
  let leafLs (ps : Array Expr) : MetaM (Array Expr) :=
    leafIdx.mapM fun j => do
      forallTelescope (← instantiateForall ctors[j]!.type ps) fun fs _ => do lift (← tupleTy fs)
  let nodeLs (ps : Array Expr) : MetaM (Array Expr) :=
    nodeIdx.mapM fun j => do
      forallTelescope (← instantiateForall ctors[j]!.type ps) fun fs _ => do
        lift (← tupleTy (fs.eraseIdx! childPos[j]!.get!.1))
  let sumOf (Ls : Array Expr) : MetaM (Expr × Array Expr) := do
    let sels ← sumSels s Ls
    return (dpair sels[0]!, sels)
  let rose (L N : Expr) := mkApp2 (.const ``ImplAux.Rose [u]) L N
  -- the type
  let tyVal ← forallTelescope ind.type fun ps _ => do
    let (L, _) ← sumOf (← leafLs ps)
    let (N, _) ← sumOf (← nodeLs ps)
    mkLambdaFVars ps (rose L N)
  addDef (implName I) lvls ind.type tyVal
  -- the constructors
  for j in [0:nc] do
    let c := ctors[j]!
    let .ctorInfo cv := c | throwError "not a constructor: {c.name}"
    let ty := imp c.type
    let val ← forallBoundedTelescope ty (some (np + cv.numFields)) fun xs _ => do
      let ps := xs.extract 0 np
      let fs := xs.extract np xs.size
      let (L, selsL) ← sumOf (← leafLs ps)
      let (N, selsN) ← sumOf (← nodeLs ps)
      match childPos[j]! with
      | none =>
        let Ls ← leafLs ps
        let k := leafIdx.idxOf j
        let x := up Ls[k]! (← tupleVal fs)
        mkLambdaFVars xs (mkApp3 (.const ``ImplAux.Rose.leaf [u]) L N (dmk selsL[0]! (succs k zero) x))
      | some (p, isArr) =>
        let Ls ← nodeLs ps
        let k := nodeIdx.idxOf j
        let x := up Ls[k]! (← tupleVal (fs.eraseIdx! p))
        let elemTy := mkAppN (.const (implName I) (lvls.map mkLevelParam)) ps
        let children := if isArr then mkApp2 (.const ``Array.toList [u]) elemTy fs[p]! else fs[p]!
        mkLambdaFVars xs
          (mkApp4 (.const ``ImplAux.Rose.node [u]) L N (dmk selsN[0]! (succs k zero) x) children)
    addDef (implName c.name) c.levelParams ty val
  -- the recursors
  let rc ← getConstInfo recName
  let us := rc.levelParams.map mkLevelParam
  let v := us.head!
  let nmot := 1 + ind.numNested
  -- the kinds of the motives after the first: an array (true) or a list (false)
  let motKinds ← forallBoundedTelescope rc.type (some (np + nmot)) fun xs _ => do
    let mots := xs.extract (np + 1) (np + nmot)
    mots.mapM fun m => do
      forallTelescope (← inferType m) fun ys _ => do
        let d ← inferType ys[0]!
        if d.isAppOfArity ``Array 1 then pure true
        else if d.isAppOfArity ``List 1 then pure false
        else throwError "an auxiliary type that is not an array or a list: {d}"
  -- the minor premises: of the constructors, then of `Array.mk`, of `List.nil` and `List.cons`
  let nmin := nc + motKinds.foldl (fun n a => n + if a then 1 else 2) 0
  let some listMot := motKinds.idxOf? false | throwError "no list of children"
  let arrMot := motKinds.idxOf? true
  let minorPos (k : Nat) : Nat := Id.run do
    -- the first minor premise of the auxiliary motive `k`
    let mut n := nc
    for i in [0:k] do n := n + if motKinds[i]! then 1 else 2
    return n
  let auxName (k : Nat) : Name := implName auxRecs[k]!
  let lp := minorPos listMot
  let lrec := auxName listMot
  let withRec {α} [Inhabited α] (R : Name)
      (k : Array Expr → Array Expr → Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
    let ri ← getConstInfo R
    forallBoundedTelescope (imp ri.type) (some (np + nmot + nmin + 1)) fun xs _ => do
      k xs (xs.extract 0 np) (xs.extract np (np + nmot)) (xs.extract (np + nmot) (np + nmot + nmin))
        xs[np + nmot + nmin]!
  -- `fold cs b`: from the recursor at the children (`ImplAux.Rose.Below`), the motive of the list
  let mkFold (L N elemTy m1 ml mnil mcons cs b : Expr) : MetaM Expr := do
    let below (cs : Expr) := mkAppN (.const ``ImplAux.Rose.Below [u, v]) #[L, N, m1, cs]
    let listTy := mkApp (.const ``List [u]) elemTy
    let mot ← withLocalDeclD `cs listTy fun cs => do
      mkLambdaFVars #[cs] (← mkArrow (below cs) (mkApp ml cs))
    let nil ← withLocalDeclD `b (below (mkApp (.const ``List.nil [u]) elemTy)) fun b => mkLambdaFVars #[b] mnil
    let cons ← withLocalDeclD `head elemTy fun h => withLocalDeclD `tail listTy fun tl =>
      withLocalDeclD `r (mkApp mot tl).headBeta fun r =>
        withLocalDeclD `b (below (mkApp3 (.const ``List.cons [u]) elemTy h tl)) fun b => do
          mkLambdaFVars #[h, tl, r, b]
            (mkAppN mcons #[h, tl, .proj ``PProd 0 b, mkApp r (.proj ``PProd 1 b)])
    return mkApp (← mkAppOptM ``List.rec #[elemTy, mot, nil, cons, cs]) b
  -- what the recursor at the children gives for the field, from `fold`
  let ihOf (isArr : Bool) (mins : Array Expr) (cs fold : Expr) : Expr :=
    if isArr then mkAppN mins[minorPos arrMot.get!]! #[cs, fold] else fold
  let rval ← withRec recName fun xs ps mots mins t => do
    let (L, selsL) ← sumOf (← leafLs ps)
    let (N, selsN) ← sumOf (← nodeLs ps)
    let LsL ← leafLs ps
    let LsN ← nodeLs ps
    let elemTy := mkAppN (.const (implName I) (lvls.map mkLevelParam)) ps
    let m1 := mots[0]!
    let ml := mots[1 + listMot]!
    let lf ← withLocalDeclD `l L fun l => do
      let e ← sumElim LsL selsL
        (fun tag x => mkApp m1 (mkApp3 (.const ``ImplAux.Rose.leaf [u]) L N (dmk selsL[0]! tag x)))
        (fun k x => do
          let .ctorInfo cv := ctors[leafIdx[k]!]! | throwError "not a constructor"
          return mkAppN mins[leafIdx[k]!]! (tupleProjs cv.numFields (.proj ``PULift 0 x)))
      mkLambdaFVars #[l] (mkApp2 e (.proj ``ImplAux.DPair 0 l) (.proj ``ImplAux.DPair 1 l)).headBeta
    let listTy := mkApp (.const ``List [u]) elemTy
    let nd ← withLocalDeclD `n N fun n => withLocalDeclD `cs listTy fun cs =>
      withLocalDeclD `b (mkAppN (.const ``ImplAux.Rose.Below [u, v]) #[L, N, m1, cs]) fun b => do
        let fold ← mkFold L N elemTy m1 ml mins[lp]! mins[lp + 1]! cs b
        let e ← sumElim LsN selsN
          (fun tag x => mkApp m1 (mkApp4 (.const ``ImplAux.Rose.node [u]) L N (dmk selsN[0]! tag x) cs))
          (fun k x => do
            let j := nodeIdx[k]!
            let .ctorInfo cv := ctors[j]! | throwError "not a constructor"
            let (p, isArr) := childPos[j]!.get!
            let flds := tupleProjs (cv.numFields - 1) (.proj ``PULift 0 x)
            let field := if isArr then mkApp2 (.const ``Array.mk [u]) elemTy cs else cs
            let args := flds.insertIdx! p field
            return mkAppN mins[j]! (args.push (ihOf isArr mins cs fold)))
        mkLambdaFVars #[n, cs, b] (mkApp2 e (.proj ``ImplAux.DPair 0 n) (.proj ``ImplAux.DPair 1 n)).headBeta
    mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.rec [u, v]) #[L, N, m1, lf, nd, t])
  addDef (implName recName) rc.levelParams (imp rc.type) rval
  -- the list of children by `List.rec`, with `rec` at the elements
  let lval ← withRec auxRecs[listMot]! fun xs ps mots mins t => do
    let pre := xs.extract 0 (xs.size - 1)
    let elemTy := mkAppN (.const (implName I) (lvls.map mkLevelParam)) ps
    let ml := mots[1 + listMot]!
    let cons ← withLocalDeclD `head elemTy fun h => withLocalDeclD `tail (mkApp (.const ``List [u]) elemTy) fun tl =>
      withLocalDeclD `ih (mkApp ml tl) fun r => do
        mkLambdaFVars #[h, tl, r]
          (mkAppN mins[lp + 1]! #[h, tl, mkAppN (.const (implName recName) us) (pre.push h), r])
    mkLambdaFVars xs (← mkAppOptM ``List.rec #[elemTy, ml, mins[lp]!, cons, t])
  addDef lrec rc.levelParams (imp (← getConstInfo auxRecs[listMot]!).type) lval
  if let some am := arrMot then
    let ap := minorPos am
    let aval ← withRec auxRecs[am]! fun xs ps _ mins t => do
      let pre := xs.extract 0 (xs.size - 1)
      let elemTy := mkAppN (.const (implName I) (lvls.map mkLevelParam)) ps
      let l := mkApp2 (.const ``Array.toList [u]) elemTy t
      mkLambdaFVars xs (mkAppN mins[ap]! #[l, mkAppN (.const lrec us) (pre.push l)])
    addDef (auxName am) rc.levelParams (imp (← getConstInfo auxRecs[am]!).type) aval
  -- how the recursors compute: Lean's rules, at the implementations
  for R in #[recName] ++ auxRecs do
    let .recInfo rv ← getConstInfo R | throwError "not a recursor: {R}"
    for rule in rv.rules do
      let (type, value) ← forallBoundedTelescope (imp rv.type) (some (np + nmot + nmin)) fun pre rest => do
        let .forallE _ majTy _ _ := rest | throwError "no major premise"
        let cparams := majTy.getAppArgs
        let clevels := majTy.getAppFn.constLevels!
        let ci ← getConstInfo rule.ctor
        let cname := if names.contains rule.ctor then implName rule.ctor else rule.ctor
        let cty := imp (← instantiateForall (ci.type.instantiateLevelParams ci.levelParams clevels) cparams)
        forallTelescope cty fun fs _ => do
          let major := mkAppN (.const cname clevels) (cparams ++ fs)
          let lhs := mkAppN (.const (implName R) us) (pre.push major)
          let rhs := (imp (rule.rhs.instantiateLevelParams rv.levelParams us)).beta (pre ++ fs)
          let type ← mkForallFVars (pre ++ fs) (← mkEq lhs rhs)
          let j := ind.ctors.idxOf rule.ctor
          let proof ←
            if R == recName && j < nc && childPos[j]!.isSome then do
              -- `ImplAux.Rose.rec_node`, and the fold of the recursor at the children is the
              -- recursor of the list
              let (_, isArr) := childPos[j]!.get!
              let recApp ← instantiateValueLevelParams (← getConstInfo (implName R)) us
              let roseApp := recApp.beta (pre.push major)
              let rargs := roseApp.getAppArgs   -- L N m1 lf nd t
              let (L, N, m1, lf, nd) := (rargs[0]!, rargs[1]!, rargs[2]!, rargs[3]!, rargs[4]!)
              let ctorVal ← instantiateValueLevelParams (← getConstInfo cname) clevels
              let nodeApp := ctorVal.beta (cparams ++ fs)
              let nargs := nodeApp.getAppArgs  -- L N n cs
              let (n, cs) := (nargs[2]!, nargs[3]!)
              let mots := pre.extract np (np + nmot)
              let mins := pre.extract (np + nmot) (np + nmot + nmin)
              let ps := pre.extract 0 np
              let elemTy := mkAppN (.const (implName I) (lvls.map mkLevelParam)) ps
              let ml := mots[1 + listMot]!
              let allRec (cs : Expr) := mkAppN (.const ``ImplAux.Rose.allRec [u, v]) #[L, N, m1, lf, nd, cs]
              let recL (cs : Expr) := mkAppN (.const lrec us) (pre.push cs)
              let listTy := mkApp (.const ``List [u]) elemTy
              let foldAt (cs : Expr) := mkFold L N elemTy m1 ml mins[lp]! mins[lp + 1]! cs (allRec cs)
              let mot ← withLocalDeclD `cs listTy fun c => do
                mkLambdaFVars #[c] (← mkEq (← foldAt c) (recL c))
              let base ← mkEqRefl mins[lp]!
              let step ← withLocalDeclD `head elemTy fun h => withLocalDeclD `tail listTy fun tl =>
                withLocalDeclD `ih (mkApp mot tl).headBeta fun ih => do
                  let f ← withLocalDeclD `z (mkApp ml tl) fun z => do
                    mkLambdaFVars #[z]
                      (mkAppN mins[lp + 1]! #[h, tl, mkAppN (.const (implName recName) us) (pre.push h), z])
                  let pf ← mkAppOptM ``congrArg #[mkApp ml tl, none, ← foldAt tl, recL tl, f, ih]
                  mkLambdaFVars #[h, tl, ih] pf
              let foldEq ← mkAppOptM ``List.rec #[elemTy, mot, base, step, cs]
              let flds := fs.eraseIdx! childPos[j]!.get!.1
              let field := fs[childPos[j]!.get!.1]!
              let g ← withLocalDeclD `z (mkApp ml cs) fun z => do
                mkLambdaFVars #[z] (mkAppN mins[j]! ((flds.insertIdx! childPos[j]!.get!.1 field).push
                  (ihOf isArr mins cs z)))
              let h1 := mkAppN (.const ``ImplAux.Rose.rec_node [u, v]) #[L, N, m1, lf, nd, n, cs]
              let h2 ← mkAppOptM ``congrArg #[mkApp ml cs, none, ← foldAt cs, recL cs, g, foldEq]
              mkAppOptM ``Eq.trans #[none, lhs, mkAppN nd #[n, cs, allRec cs], rhs, h1, h2]
            else mkEqRefl lhs
          let value ← mkLambdaFVars (pre ++ fs) proof
          return (type, value)
      let name := if R == recName then iotaName rule.ctor else `ImplAux.Iota ++ R ++ rule.ctor
      addDecl <| .thmDecl { name, levelParams := rv.levelParams, type, value }

/-! Types with several recursive fields in a constructor (`ImplRose.lean`, `Sub`) -/

/-- The fields of a constructor at given parameters, and the positions of the recursive ones
    (fields of the type `I ..` itself). Other fields must not refer to the type, and no field
    may depend on a recursive one. -/
partial def withRecFields {α} [Inhabited α] (I : Name) (ctorTy : Expr)
    (k : Array Expr → Array Nat → MetaM α) : MetaM α :=
  let rec go (ty : Expr) (fs : Array Expr) (rs : Array Nat) : MetaM α := do
    match ty with
    | .forallE n d b bi =>
      let isRec := d.getAppFn.isConstOf I
      if !isRec && (d.find? (·.isConstOf I)).isSome then
        throwError "a recursive occurrence that is not a field of the type"
      for q in rs do
        if d.containsFVar fs[q]!.fvarId! then throwError "a field depends on a recursive field"
      withLocalDecl n bi d fun x =>
        go (b.instantiate1 x) (fs.push x) (if isRec then rs.push fs.size else rs)
    | _ => k fs rs
  go ctorTy #[] #[]

/-- Is `I` such a type: not a proposition, no indices, not mutual or nested, in `Type u`, with a
    constructor that has more than one recursive field? -/
def isMultiRec (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.numIndices != 0 || !ind.isRec || ind.all.length != 1 || ind.isNested || ind.isUnsafe then
    return false
  forallTelescope ind.type fun ps r => do
    let .sort (.succ _) := r | return false
    try
      let mut multi := false
      for c in ind.ctors do
        let ci ← getConstInfo c
        let n ← withRecFields I (← instantiateForall ci.type ps) fun _ rs => pure rs.size
        if n > 1 then multi := true
      return multi
    catch _ => return false

def arityName (I : Name) : Name := `ImplAux.Arity ++ I
def selName (I : Name) : Name := `ImplAux.Sel ++ I
def labelName (I : Name) : Name := `ImplAux.Label ++ I

/-- The implementation of such a type, by `ImplAux.Rose.Sub L N ar`: `L` is empty, `N` the sum of
    the other fields of the constructors, `ar` the number of recursive fields of a constructor.
    A constructor is `ImplAux.Rose.mkNode` at its recursive fields; `rec` is `ImplAux.Rose.recW`,
    which takes the children apart by `caseNil` and `caseCons`. The equations of the recursor
    hold by `ImplAux.Rose.recW_node`. -/
def implMultiRec (I : Name) : MetaM Unit := do
  let .inductInfo ind ← getConstInfo I | throwError "not an inductive type: {I}"
  let np := ind.numParams
  let lvls := ind.levelParams
  let lps := lvls.map mkLevelParam
  let ctors ← ind.ctors.toArray.mapM getConstInfo
  let nc := ctors.size
  let recName := mkRecName I
  let names : NameSet := ind.ctors.foldl (·.insert ·) (({} : NameSet).insert I |>.insert recName)
  let imp := toImpl names
  let s ← forallTelescope ind.type fun _ r => return r.sortLevel!
  let .succ u := s | throwError "not in Type u: {I}"
  let lift (F : Expr) : MetaM Expr := do return mkApp (.const ``PULift [s, ← getLevel F]) F
  let up (L x : Expr) : Expr := mkApp2 (.const ``PULift.up L.getAppFn.constLevels!) L.appArg! x
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let dpair (sel : Expr) := mkApp2 (.const ``ImplAux.DPair [Level.one, s]) nat sel
  let dmk (sel n x : Expr) := mkApp4 (.const ``ImplAux.DPair.mk [Level.one, s]) nat sel n x
  let recPos ← forallTelescope ind.type fun ps _ =>
    ctors.mapM fun c => do withRecFields I (← instantiateForall c.type ps) fun _ rs => pure rs
  let others (j : Nat) (fs : Array Expr) : Array Expr :=
    (Array.range fs.size).filter (!recPos[j]!.contains ·) |>.map (fs[·]!)
  let nodeLs (ps : Array Expr) : MetaM (Array Expr) :=
    (Array.range nc).mapM fun j => do
      forallTelescope (← instantiateForall ctors[j]!.type ps) fun fs _ => do
        lift (← tupleTy (others j fs))
  let L := mkConst ``PEmpty [s]
  -- the selector of `N` and `N` itself as constants, so that the terms below stay small
  let selTy ← forallTelescope ind.type fun ps _ => do mkForallFVars ps (← mkArrow nat (mkSort s))
  let selVal ← forallTelescope ind.type fun ps _ => do
    mkLambdaFVars ps (← sumSels s (← nodeLs ps))[0]!
  addDef (selName I) lvls selTy selVal
  let selAt (ps : Array Expr) := mkAppN (.const (selName I) lps) ps
  let labelTy ← forallTelescope ind.type fun ps _ => mkForallFVars ps (mkSort s)
  let labelVal ← forallTelescope ind.type fun ps _ => mkLambdaFVars ps (dpair (selAt ps))
  addDef (labelName I) lvls labelTy labelVal
  -- `N` at the parameters, with its selectors
  let mkN (ps : Array Expr) : MetaM (Expr × Array Expr × Array Expr) := do
    let Ls ← nodeLs ps
    let sels ← sumSels s Ls
    return (mkAppN (.const (labelName I) lps) ps, sels.set! 0 (selAt ps), Ls)
  -- the number of recursive fields, by the number of the constructor
  let arTy ← forallTelescope ind.type fun ps _ => do
    let (N, _, _) ← mkN ps
    mkForallFVars ps (← mkArrow N nat)
  let arVal ← forallTelescope ind.type fun ps _ => do
    let (N, _, _) ← mkN ps
    let rec byNum : List Nat → MetaM Expr
      | [] => withLocalDeclD `m nat fun m => mkLambdaFVars #[m] zero
      | k :: ks => do
        let rest ← byNum ks
        withLocalDeclD `m nat fun m => do
          let sc ← withLocalDeclD `m' nat fun m' => withLocalDeclD `r nat fun r =>
            mkLambdaFVars #[m', r] (mkApp rest m').headBeta
          mkLambdaFVars #[m]
            (mkApp4 (.const ``Nat.rec [Level.one]) (mkLambda `n .default nat nat) (succs k zero) sc m)
    let f ← byNum (recPos.toList.map (·.size))
    withLocalDeclD `n N fun n => mkLambdaFVars (ps.push n) (mkApp f (.proj ``ImplAux.DPair 0 n)).headBeta
  addDef (arityName I) lvls arTy arVal
  let arAt (ps : Array Expr) := mkAppN (.const (arityName I) lps) ps
  let rose (N : Expr) := mkApp2 (.const ``ImplAux.Rose [u]) L N
  -- the type
  let tyVal ← forallTelescope ind.type fun ps _ => do
    let (N, _, _) ← mkN ps
    mkLambdaFVars ps (mkAppN (.const ``ImplAux.Rose.Sub [u]) #[L, N, arAt ps])
  addDef (implName I) lvls ind.type tyVal
  let implTy (ps : Array Expr) := mkAppN (.const (implName I) lps) ps
  let listOf (T : Expr) (xs : Array Expr) : Expr :=
    xs.foldr (fun x acc => mkApp3 (.const ``List.cons [u]) T x acc) (mkApp (.const ``List.nil [u]) T)
  -- the constructors
  for j in [0:nc] do
    let c := ctors[j]!
    let .ctorInfo cv := c | throwError "not a constructor: {c.name}"
    let ty := imp c.type
    let val ← forallBoundedTelescope ty (some (np + cv.numFields)) fun xs _ => do
      let ps := xs.extract 0 np
      let fs := xs.extract np xs.size
      let (N, sels, Ls) ← mkN ps
      let n := dmk sels[0]! (succs j zero) (up Ls[j]! (← tupleVal (others j fs)))
      let cs := listOf (implTy ps) (recPos[j]!.map (fs[·]!))
      let h ← mkEqRefl (succs recPos[j]!.size zero)
      mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.mkNode [u]) #[L, N, arAt ps, n, cs, h])
    addDef (implName c.name) c.levelParams ty val
  -- the recursor
  let rc ← getConstInfo recName
  let rty := imp rc.type
  let us := rc.levelParams.map mkLevelParam
  let v := us.head!
  -- the sort of `Below MW cs → MW r`
  let vP := Level.imax (Level.max Level.one v) v
  let rval ← forallBoundedTelescope rty (some (np + 1 + nc + 1)) fun xs _ => do
    let ps := xs.extract 0 np
    let motive := xs[np]!
    let mins := xs.extract (np + 1) (np + 1 + nc)
    let t := xs[np + 1 + nc]!
    let (N, sels, Ls) ← mkN ps
    let ar := arAt ps
    let R := rose N
    let listR := mkApp (.const ``List [u]) R
    let MW := mkAppN (.const ``ImplAux.Rose.MW [u, v]) #[L, N, ar, motive]
    let below (cs : Expr) := mkAppN (.const ``ImplAux.Rose.Below [u, v]) #[L, N, MW, cs]
    let node (n cs : Expr) := mkAppN (.const ``ImplAux.Rose.node [u]) #[L, N, n, cs]
    let wf (r : Expr) := mkAppN (.const ``ImplAux.Rose.Wf [u]) #[L, N, ar, r]
    let sub (r h : Expr) := mkAppN (.const ``Subtype.mk [s]) #[R, mkAppN (.const ``ImplAux.Rose.Wf [u]) #[L, N, ar], r, h]
    let nd ← withLocalDeclD `n N fun n => withLocalDeclD `cs listR fun cs =>
      withLocalDeclD `b (below cs) fun b => do
        let e ← sumElim Ls sels
          (fun tag x => mkApp MW (node (dmk sels[0]! tag x) cs))
          (fun j x => do
            let nj := dmk sels[0]! (succs j zero) x
            let rs := recPos[j]!
            let k := rs.size
            -- `P cs' = Below MW cs' → MW (node nj cs')`
            let P ← withLocalDeclD `cs listR fun c => do
              mkLambdaFVars #[c] (← mkArrow (below c) (mkApp MW (node nj c)))
            -- at the children `as`: the minor premise
            let atKids (as : Array Expr) : MetaM Expr := do
              let csK := listOf R as
              withLocalDeclD `b (below csK) fun b => withLocalDeclD `h (wf (node nj csK)) fun h => do
                let kids := mkAppN (.const ``ImplAux.Rose.wf_kids [u]) #[L, N, ar, nj, csK, h]
                let mut pf := kids
                let mut bl := b
                let mut subs := #[]
                let mut ihs := #[]
                -- `AllB (a :: rest) _` is `And (Wf a) (AllB rest _)`; by `And.left` and
                -- `And.right`, since the checker has no projections out of propositions
                let allB (cs : Expr) := mkAppN (.const ``ImplAux.Rose.AllB [u]) #[L, N, cs,
                  mkAppN (.const ``ImplAux.Rose.allRec [u, Level.one])
                    #[L, N, mkLambda `r .default R (mkSort Level.zero),
                      mkAppN (.const ``ImplAux.Rose.lfW [u]) #[L],
                      mkAppN (.const ``ImplAux.Rose.ndW [u]) #[L, N, ar], cs]]
                for i in [0:k] do
                  let rest := listOf R (as.extract (i + 1) k)
                  let hi := mkAppN (mkConst ``And.left) #[wf as[i]!, allB rest, pf]
                  let s' := sub as[i]! hi
                  subs := subs.push s'
                  ihs := ihs.push (mkApp (Expr.proj ``PProd 0 bl) hi)
                  pf := mkAppN (mkConst ``And.right) #[wf as[i]!, allB rest, pf]
                  bl := .proj ``PProd 1 bl
                let .ctorInfo cv := ctors[j]! | throwError "not a constructor"
                let oth := tupleProjs (cv.numFields - k) (.proj ``PULift 0 x)
                let mut args := #[]
                let mut oi := 0
                let mut ri := 0
                for f in [0:cv.numFields] do
                  if rs.contains f then
                    args := args.push subs[ri]!
                    ri := ri + 1
                  else
                    args := args.push oth[oi]!
                    oi := oi + 1
                mkLambdaFVars #[b, h] (mkAppN mins[j]! (args ++ ihs))
            -- take the list apart: `go i P as` for the children `as` so far, `i` still to come
            let rec go (i : Nat) (P : Expr) (as : Array Expr) : MetaM Expr := do
              match i with
              | 0 =>
                let x ← atKids as
                return mkAppN (.const ``ImplAux.Rose.caseNil [u, vP]) #[R, P, x]
              | i + 1 =>
                let f ← withLocalDeclD `a R fun a => withLocalDeclD `t listR fun tl => do
                  let htTy ← mkEq (mkAppN (.const ``ImplAux.Rose.len [u]) #[R, tl]) (succs i zero)
                  withLocalDeclD `ht htTy fun ht => do
                    let P' ← withLocalDeclD `cs listR fun c => do
                      mkLambdaFVars #[c] (mkApp P (mkApp3 (.const ``List.cons [u]) R a c)).headBeta
                    mkLambdaFVars #[a, tl, ht] (mkApp2 (← go i P' (as.push a)) tl ht)
                return mkAppN (.const ``ImplAux.Rose.caseCons [u, vP]) #[R, P, succs i zero, f]
            let split ← go k P #[]
            withLocalDeclD `h (wf (node nj cs)) fun h => do
              let hl := mkAppN (.const ``ImplAux.Rose.wf_len [u]) #[L, N, ar, nj, cs, h]
              mkLambdaFVars #[h] (mkAppN split #[cs, hl, b, h]))
        mkLambdaFVars #[n, cs, b] (mkApp2 e (.proj ``ImplAux.DPair 0 n) (.proj ``ImplAux.DPair 1 n)).headBeta
    mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.recW [u, v]) #[L, N, ar, motive, nd, t])
  addDef (implName recName) rc.levelParams rty rval
  -- how the recursor computes: by `recW_node`
  let .recInfo rv ← getConstInfo recName | throwError "not a recursor: {recName}"
  for rule in rv.rules do
    let (type, value) ← forallBoundedTelescope rty (some (np + 1 + nc)) fun pre rest => do
      let .forallE _ majTy _ _ := rest | throwError "no major premise"
      let cparams := majTy.getAppArgs
      let clevels := majTy.getAppFn.constLevels!
      let ci ← getConstInfo rule.ctor
      let cty := imp (← instantiateForall (ci.type.instantiateLevelParams ci.levelParams clevels) cparams)
      forallTelescope cty fun fs _ => do
        let major := mkAppN (.const (implName rule.ctor) clevels) (cparams ++ fs)
        let lhs := mkAppN (.const (implName recName) us) (pre.push major)
        let rhs := (imp (rule.rhs.instantiateLevelParams rv.levelParams us)).beta (pre ++ fs)
        let type ← mkForallFVars (pre ++ fs) (← mkEq lhs rhs)
        let recApp := (← instantiateValueLevelParams (← getConstInfo (implName recName)) us).beta (pre.push major)
        let rargs := recApp.getAppArgs   -- L N ar motive nd t
        let ctorApp := (← instantiateValueLevelParams (← getConstInfo (implName rule.ctor)) clevels).beta
          (cparams ++ fs)
        let cargs := ctorApp.getAppArgs  -- L N ar n cs h
        let N := cargs[1]!
        let R := rose N
        let subT := mkAppN (.const ``ImplAux.Rose.Sub [u]) #[L, N, cargs[2]!]
        let val := mkAppN (.const ``Subtype.val [s]) #[R, mkAppN (.const ``ImplAux.Rose.Wf [u]) #[L, N, cargs[2]!]]
        let cs := mkAppN (.const ``ImplAux.Rose.lmap [u]) #[subT, R, val, cargs[4]!]
        let h := Expr.proj ``Subtype 1 major
        let proof := mkAppN (.const ``ImplAux.Rose.recW_node [u, v])
          #[rargs[0]!, rargs[1]!, rargs[2]!, rargs[3]!, rargs[4]!, cargs[3]!, cs, h]
        return (type, ← mkLambdaFVars (pre ++ fs) proof)
    addDecl <| .thmDecl { name := iotaName rule.ctor, levelParams := rv.levelParams, type, value }

/-! Families: indexed and mutual types -/

/-- A recursive field of a constructor: its position among the fields, the number of its type in
    the group, and its index arguments. -/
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

/-- The fields of a constructor of the group `Is` at given parameters (`np` of them), its
    recursive fields, and the number and index arguments of the type it builds. A recursive field
    is of a type of the group itself, at the parameters; other fields must not refer to the group,
    and neither other fields nor indices may depend on a recursive field. -/
partial def withFamFields {α} [Inhabited α] (Is : Array Name) (np : Nat) (ctorTy : Expr)
    (k : Array Expr → Array RecField → Nat → Array Expr → MetaM α) : MetaM α :=
  let rec go (ty : Expr) (fs : Array Expr) (rs : Array RecField) : MetaM α := do
    match ty with
    | .forallE n d b bi =>
      for r in rs do
        if d.containsFVar fs[r.pos]!.fvarId! then throwError "a field depends on a recursive field"
      let t? := groupIdx Is d
      let args := d.getAppArgs
      match t? with
      | some _ =>
        if args.any (mentionsGroup Is) then throwError "a nested recursive occurrence"
      | none =>
        if mentionsGroup Is d then
          throwError "a recursive occurrence that is not a field of a type of the group"
      withLocalDecl n bi d fun x =>
        go (b.instantiate1 x) (fs.push x)
          (match t? with
           | some t => rs.push { pos := fs.size, ty := t, idx := args.extract np args.size }
           | none => rs)
    | body =>
      let some t := groupIdx Is body | throwError "a constructor of another type"
      let args := body.getAppArgs
      let idx := args.extract np args.size
      for r in rs do
        if idx.any (·.containsFVar fs[r.pos]!.fvarId!) then
          throwError "an index depends on a recursive field"
      k fs rs t idx
  go ctorTy #[] #[]

/-- Is `I` of a group of types that `implFamily` implements: recursive, indexed or mutual, not
    nested, in `Type u`, and with constructors whose recursive occurrences are fields of types of
    the group? -/
def isFamily (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.isUnsafe || ind.isNested then return false
  if !(ind.isRec || ind.numIndices != 0 || ind.all.length != 1) then return false
  if I == ``Nat then return false
  let Is := ind.all.toArray
  try
    for J in Is do
      let .inductInfo jnd ← getConstInfo J | return false
      if jnd.numParams != ind.numParams then return false
      let ok ← forallTelescope jnd.type fun _ r =>
        return r.isSort && r.sortLevel!.dec.isSome
      if !ok then return false
      for c in jnd.ctors do
        let ci ← getConstInfo c
        forallBoundedTelescope jnd.type (some jnd.numParams) fun ps _ => do
          withFamFields Is jnd.numParams (← instantiateForall ci.type ps) fun _ _ _ _ => pure ()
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

/-- The implementation of a group of types (`ind.all` of `I`), by `ImplAux.Rose.Fam N S ar out inp`:
    `N` is the sum of the other fields of all constructors of the group, `S` the sum of the index
    tuples of the types (a type's number with its indices: the signature), `ar` the number of
    recursive fields of a constructor, `out` the signature of the type a constructor builds and
    `inp n k` that of its `k`-th recursive field. A type at its indices is `Fam` at its signature;
    a constructor is `ImplAux.Rose.mkNodeI`; every recursor is `ImplAux.Rose.recI` at the motive
    by signature, with one function for the nodes that takes the children apart by `caseNil` and
    `caseCons` and carries the motive along the signature by `atNode`. The equations of the
    recursors hold by `ImplAux.Rose.recI_node`. -/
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
  let mut ctors : Array ConstantInfo := #[]
  for jnd in inds do
    for c in jnd.ctors do ctors := ctors.push (← getConstInfo c)
  let nc := ctors.size
  let nt := Is.size
  let mut names : NameSet := {}
  for jnd in inds do
    names := names.insert jnd.name |>.insert (mkRecName jnd.name)
    for c in jnd.ctors do names := names.insert c
  let imp := toImpl names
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
  -- the shape of the constructors, at any parameters: positions and types of the recursive fields
  let shapes : Array (Array (Nat × Nat) × Nat) ← forallBoundedTelescope ind.type (some np) fun ps _ =>
    ctors.mapM fun c => do
      withFamFields Is np (← instantiateForall c.type ps) fun _ rs t _ =>
        pure (rs.map fun r => (r.pos, r.ty), t)
  let recPos : Array (Array Nat) := shapes.map fun (rs, _) => rs.map (·.1)
  let others (j : Nat) (fs : Array Expr) : Array Expr :=
    (Array.range fs.size).filter (!recPos[j]!.contains ·) |>.map (fs[·]!)
  -- the fields of constructor `j` at `ps`, with what `withFamFields` gives
  let atCtor {α} [Inhabited α] (ps : Array Expr) (j : Nat)
      (k : Array Expr → Array RecField → Nat → Array Expr → MetaM α) : MetaM α := do
    withFamFields Is np (← instantiateForall ctors[j]!.type ps) k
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
  -- signatures: the number of a type with the tuple of its indices
  let idxLs (ps : Array Expr) : MetaM (Array Expr) :=
    inds.mapM fun jnd => do
      forallTelescope (← instantiateForall jnd.type ps) fun is _ => do lift (← tupleTy is)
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
  -- the signature of type `t` at the indices `vs`
  let sigAt (ps : Array Expr) (t : Nat) (vs : Array Expr) : MetaM Expr := do
    let (_, ssels, sLs) ← mkS ps
    forallTelescope (← instantiateForall inds[t]!.type ps) fun is _ => do
      let e := dmk ssels[0]! (succs t zero) (up sLs[t]! (← tupleVal is))
      return (e.abstract is).instantiateRev vs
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
  -- the types
  for t in [0:nt] do
    let jnd := inds[t]!
    let val ← forallTelescope jnd.type fun xs _ => do
      let ps := xs.extract 0 np
      let is := xs.extract np xs.size
      mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.Fam [u]) ((← gen ps).push (← sigAt ps t is)))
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
  -- the constructors
  for j in [0:nc] do
    let c := ctors[j]!
    let .ctorInfo cv := c | throwError "not a constructor: {c.name}"
    let ty := imp c.type
    let val ← forallBoundedTelescope ty (some (np + cv.numFields)) fun xs body => do
      let ps := xs.extract 0 np
      let fs := xs.extract np xs.size
      let g ← gen ps
      let (_, sels, Ls) ← mkN ps
      let n := dmk sels[0]! (succs j zero) (up Ls[j]! (← tupleVal (others j fs)))
      let R := rose g[0]!
      let recs := recPos[j]!.map (fs[·]!)
      let as := recs.map (.proj ``Subtype 0 ·)
      let cs := listOf R as
      -- the signatures of the recursive fields, from their types `Impl.J ps idx`
      let kidSigs ← (Array.range recs.size).mapM fun i => do
        let fty ← inferType recs[i]!
        let args := fty.getAppArgs
        sigAt ps shapes[j]!.1[i]!.2 (args.extract np args.size)
      -- `AllB cs _` and `KidsOk cs`, element by element
      let mut allB := mkConst ``True.intro
      let mut kids := mkConst ``True.intro
      for i' in [0:as.size] do
        let i := as.size - 1 - i'
        let rest := listOf R (as.extract (i + 1) as.size)
        let pf := .proj ``Subtype 1 recs[i]!
        let wfT := wfI g as[i]!
        let sgT := sigEq g as[i]! kidSigs[i]!
        allB := andI wfT (allBT g rest) (andL wfT sgT pf) allB
        kids := andI (sigEq g as[i]! (mkApp2 g[4]! n (succs i zero)))
          (kidsFrom g n rest (succs (i + 1) zero)) (andR wfT sgT pf) kids
      let h := andI (lenT g n cs) (mkAnd (allBT g cs) (kidsOk g n cs))
        (← mkEqRefl (succs as.size zero)) (andI (allBT g cs) (kidsOk g n cs) allB kids)
      let sig ← sigAt ps shapes[j]!.2 (body.getAppArgs.extract np body.getAppArgs.size)
      mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.mkNodeI [u]) (g ++ #[n, cs, h, sig, ← mkEqRefl sig]))
    addDef (implName c.name) c.levelParams ty val
  -- the recursors
  for t in [0:nt] do
    let jnd := inds[t]!
    let recName := mkRecName jnd.name
    let rc ← getConstInfo recName
    let rty := imp rc.type
    let us := rc.levelParams.map mkLevelParam
    if rc.levelParams.length == lvls.length then throwError "a recursor into Prop only: {recName}"
    let v := us.head!
    let nidx := jnd.numIndices
    let rval ← forallBoundedTelescope rty (some (np + nt + nc + nidx + 1)) fun xs _ => do
      let ps := xs.extract 0 np
      let motives := xs.extract np (np + nt)
      let mins := xs.extract (np + nt) (np + nt + nc)
      let is := xs.extract (np + nt + nc) (np + nt + nc + nidx)
      let major := xs[np + nt + nc + nidx]!
      let g ← gen ps
      let (N, sels, Ls) ← mkN ps
      let (S, ssels, sLs) ← mkS ps
      let R := rose N
      let listR := mkApp (.const ``List [u]) R
      let fam (sg : Expr) := mkAppN (.const ``ImplAux.Rose.Fam [u]) (g.push sg)
      -- the motive by signature
      let msel ← sumElim sLs ssels
        (fun tag d => Expr.forallE `x (fam (dmk ssels[0]! tag d)) (mkSort v) .default)
        (fun t' d => do
          let ni := inds[t']!.numIndices
          let ivs := tupleProjs ni (.proj ``PULift 0 d)
          withLocalDeclD `x (fam (dmk ssels[0]! (succs t' zero) d)) fun x =>
            mkLambdaFVars #[x] (mkAppN motives[t']! (ivs.push x)))
      let M ← withLocalDeclD `s S fun sv => withLocalDeclD `x (fam sv) fun x =>
        mkLambdaFVars #[sv, x] (mkApp3 msel (.proj ``ImplAux.DPair 0 sv) (.proj ``ImplAux.DPair 1 sv) x)
      let gM := g.push M
      let MWI := mkAppN (.const ``ImplAux.Rose.MWI [u, v]) gM
      let below (cs : Expr) :=
        mkAppN (.const ``ImplAux.Rose.Below [u, Level.imax s v]) #[E, N, MWI, cs]
      let node (n cs : Expr) := mkAppN (.const ``ImplAux.Rose.node [u]) #[E, N, n, cs]
      let outN (n : Expr) := mkApp g[3]! n
      let inpN (n : Expr) (i : Nat) := mkApp2 g[4]! n (succs i zero)
      let pred (sg : Expr) := mkLambda `r .default R (mkAnd (wfI g (.bvar 0)) (sigEq g (.bvar 0) sg))
      let subMk (sg r h : Expr) := mkAppN (.const ``Subtype.mk [s]) #[R, pred sg, r, h]
      let nd ← withLocalDeclD `n N fun n => withLocalDeclD `cs listR fun cs =>
        withLocalDeclD `b (below cs) fun b => do
          let e ← sumElim Ls sels
            (fun tag x => mkApp MWI (node (dmk sels[0]! tag x) cs))
            (fun j x => do
              let nj := dmk sels[0]! (succs j zero) x
              let rs := recPos[j]!
              let k := rs.size
              let h0T (c : Expr) := mkAnd (wfI g (node nj c)) (sigEq g (node nj c) (outN nj))
              -- `P cs' = Below MWI cs' → (h0 : _) → M (out nj) ⟨node nj cs', h0⟩`
              let P ← withLocalDeclD `cs listR fun c => do
                let goal ← withLocalDeclD `h0 (h0T c) fun h0 => do
                  mkForallFVars #[h0] (mkApp2 M (outN nj) (subMk (outN nj) (node nj c) h0))
                mkLambdaFVars #[c] (← mkArrow (below c) goal)
              let vP ← withLocalDeclD `cs listR fun c => getLevel (mkApp P c).headBeta
              let atKids (as : Array Expr) : MetaM Expr := do
                let csK := listOf R as
                withLocalDeclD `b (below csK) fun b => withLocalDeclD `h0 (h0T csK) fun h0 => do
                  let parts := mkAppN (.const ``ImplAux.Rose.wfI_parts [u])
                    (g ++ #[nj, csK, andL (wfI g (node nj csK)) (sigEq g (node nj csK) (outN nj)) h0])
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
                    let sgT := sigEq g as[i]! (inpN nj i)
                    let wf := andL wfT (allBT g rest) allB
                    allB := andR wfT (allBT g rest) allB
                    let kT := kidsFrom g nj rest (succs (i + 1) zero)
                    let sg := andL sgT kT kids
                    kids := andR sgT kT kids
                    let pf := andI wfT sgT wf sg
                    subs := subs.push (subMk (inpN nj i) as[i]! pf)
                    ihs := ihs.push (mkApp2 (Expr.proj ``PProd 0 bl) (inpN nj i) pf)
                    bl := .proj ``PProd 1 bl
                  let .ctorInfo cv := ctors[j]! | throwError "not a constructor"
                  let oth := tupleProjs (cv.numFields - k) (.proj ``PULift 0 x)
                  let mut args := #[]
                  let mut oi := 0
                  let mut ri := 0
                  for f in [0:cv.numFields] do
                    if rs.contains f then
                      args := args.push subs[ri]!
                      ri := ri + 1
                    else
                      args := args.push oth[oi]!
                      oi := oi + 1
                  mkLambdaFVars #[b, h0] (mkAppN mins[j]! (args ++ ihs))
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
                  (g ++ #[nj, cs, andL (wfI g (node nj cs)) (sigEq g (node nj cs) (outN nj)) h0])
                let hl := andL (lenT g nj cs) (mkAnd (allBT g cs) (kidsOk g nj cs)) parts
                mkLambdaFVars #[h0] (mkAppN split #[cs, hl, b, h0])
              return mkAppN (.const ``ImplAux.Rose.atNode [u, v]) (gM ++ #[nj, cs, f]))
          mkLambdaFVars #[n, cs, b] (mkApp2 e (.proj ``ImplAux.DPair 0 n) (.proj ``ImplAux.DPair 1 n)).headBeta
      mkLambdaFVars xs (mkAppN (.const ``ImplAux.Rose.recI [u, v]) (gM ++ #[nd, ← sigAt ps t is, major]))
    addDef (implName recName) rc.levelParams rty rval
  -- how the recursors compute: by `recI_node` (after all of them, which the equations mention)
  for t in [0:nt] do
    let recName := mkRecName inds[t]!.name
    let rty := imp (← getConstInfo recName).type
    let .recInfo rv ← getConstInfo recName | throwError "not a recursor: {recName}"
    let us := rv.levelParams.map mkLevelParam
    let v := us.head!
    for rule in rv.rules do
      let (type, value) ← forallBoundedTelescope rty (some (np + nt + nc)) fun pre _ => do
        let ps := pre.extract 0 np
        let ci ← getConstInfo rule.ctor
        let cty := imp (← instantiateForall (ci.type.instantiateLevelParams ci.levelParams lps) ps)
        forallTelescope cty fun fs body => do
          let idx := body.getAppArgs.extract np body.getAppArgs.size
          let major := mkAppN (.const (implName rule.ctor) lps) (ps ++ fs)
          let lhs := mkAppN (.const (implName recName) us) (pre ++ idx |>.push major)
          let rhs := (imp (rule.rhs.instantiateLevelParams rv.levelParams us)).beta (pre ++ fs)
          let type ← mkForallFVars (pre ++ fs) (← mkEq lhs rhs)
          let recApp := (← instantiateValueLevelParams (← getConstInfo (implName recName)) us).beta
            (pre ++ idx |>.push major)
          let rargs := recApp.getAppArgs   -- N S ar out inp M nd s t
          let ctorApp := (← instantiateValueLevelParams (← getConstInfo (implName rule.ctor)) lps).beta
            (ps ++ fs)
          let cargs := ctorApp.getAppArgs  -- N S ar out inp n cs h s e
          let h := Expr.proj ``Subtype 1 major
          let proof := mkAppN (.const ``ImplAux.Rose.recI_node [u, v])
            ((rargs.extract 0 7) ++ #[cargs[5]!, cargs[6]!, rargs[7]!, h])
          return (type, ← mkLambdaFVars (pre ++ fs) proof)
      addDecl <| .thmDecl { name := iotaName rule.ctor, levelParams := rv.levelParams, type, value }

/-! Inductive predicates -/

/-- Is `I` an inductive predicate that eliminates into `Prop` only? -/
def isIndPred (I : Name) : MetaM Bool := do
  let .inductInfo ind ← getConstInfo I | return false
  if ind.all.length != 1 || ind.isNested then return false
  let some (.recInfo rv) := (← getEnv).find? (mkRecName I) | return false
  if rv.levelParams.length != ind.levelParams.length then return false
  forallTelescope ind.type fun _ r => return r.isProp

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
    forallTelescope (← instantiateForall ind.type ps) fun is _ => mkForallFVars is prop
  -- the type: `fun ps is => ∀ P, closed P → P is`
  let tyVal ← forallTelescope ind.type fun xs _ => do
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
    let Q ← forallTelescope (← instantiateForall ind.type ps) fun js _ =>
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
      if ← isPropStructure n then
        implPropStructure n
      else if ← isPropSingle n then
        let env ← getEnv
        try implPropSingle n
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
      else if ← isLinearRec n then
        let env ← getEnv
        try implLinearRec n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isMultiRec n then
        let env ← getEnv
        try implMultiRec n
        catch e =>
          setEnv env
          logWarning m!"no implementation generated for {n}: {e.toMessageData}"
      else if ← isFamily n then
        let env ← getEnv
        try implFamily n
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

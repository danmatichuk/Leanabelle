/-
Generating implementations (see `Impl.lean`) and exporting.

`#port_dump "file" c₁ c₂ …` writes the constants `cᵢ` with everything they depend on, together
with the implementations. Before that it generates the implementations that follow a fixed
recipe and are not there yet:

* for a structure in `Prop` whose fields are all proofs: the type as the impredicative encoding
  of its constructor, the constructor, the projection functions, `rec` and `casesOn`. The
  projections of a proof are proofs, so everything that has to hold by computation holds by proof
  irrelevance.

  lean -o ImplGen.olean ImplGen.lean
-/
import Dump
import Impl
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

/-- Generate what is missing for the cone of `roots`; the names to export. -/
def prepare (roots : List Name) : MetaM (List Name) := do
  let c := cone (← getEnv) roots
  for n in c.toList do
    unless (← getEnv).contains (implName n) do
      if ← isPropStructure n then
        implPropStructure n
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

/-
Exporting Lean modules one by one, like theories that import each other.

`#port_modules "dir"` takes the modules that `Modules.roots` import (transitively), in an order
in which every module comes after its imports, followed by `Modules.last`, and writes one file `dir/<module>.sexp` for
each, with the constants that the module declares; and `dir/modules.txt`, the list of the
modules in that order. A constant of another module is only referred to by name, except one of
a module outside the chain (`foreignDeps`), which is written with the first module that needs it.

A module's file also has the implementations (`Impl.lean`) of its constants: the ones written
by hand, and the ones that `ImplGen.lean` generates, here for every structure in `Prop` and
every inductive predicate of the module, and the recursor of every structure. An implementation is written before the constant it
stands in for, so that a file lists its declarations in an order in which they can be checked.

  LEAN_PATH=. lean -o Modules.olean Modules.lean
  LEAN_PATH=. lean Export.lean                        (writes ../export/mod)
-/
import ImplGen
import Targets
open Lean Meta Elab Command

namespace Modules

/-- The modules that `m` imports, and `m`, every module after its imports. -/
partial def closure (env : Environment) (m : Name) (seen : NameSet) (acc : Array Name) :
    NameSet × Array Name := Id.run do
  if seen.contains m then return (seen, acc)
  let mut seen := seen.insert m
  let mut acc := acc
  let some idx := env.getModuleIdx? m | return (seen, acc)
  for imp in env.header.moduleData[idx.toNat]!.imports do
    (seen, acc) := closure env imp.module seen acc
  return (seen, acc.push m)

def isImplName (n : Name) : Bool := (`Impl).isPrefixOf n || (`ImplAux).isPrefixOf n

/-- The constants that a module declares, apart from unsafe and partial ones. -/
def moduleConsts (env : Environment) (m : Name) : Array Name := Id.run do
  let some idx := env.getModuleIdx? m | return #[]
  let mut ns := #[]
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !ci.isUnsafe && !ci.isPartial then
      ns := ns.push n
  return ns.qsort (fun a b => a.toString < b.toString)

/-- Generate the implementations that follow a fixed recipe, for the given constants. -/
def generate (ns : Array Name) : MetaM Unit := do
  for n in ns do
    unless (← getEnv).contains (ImplGen.implName n) do
      if ← ImplGen.isPropStructure n then
        let env ← getEnv
        try ImplGen.implPropStructure n
        catch _ => setEnv env
      else if ← ImplGen.isPropSingle n then
        let env ← getEnv
        try ImplGen.implPropSingle n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isIndPred n then
        let env ← getEnv
        try ImplGen.implIndPred n
        catch _ => setEnv env
      else if ← ImplGen.isSumType n then
        let env ← getEnv
        try ImplGen.implSumType n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isLinearRec n then
        let env ← getEnv
        try ImplGen.implLinearRec n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isNestedTree n then
        let env ← getEnv
        try ImplGen.implNested n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isMultiRec n then
        let env ← getEnv
        try ImplGen.implMultiRec n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isFamily n then
        let env ← getEnv
        try ImplGen.implFamily n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isPlainStructure n then
        unless (← getEnv).contains (ImplGen.implName (mkRecName n)) do
          let env ← getEnv
          try ImplGen.implStructRec n
          catch _ => setEnv env

/-- Projections out of propositions that are implemented (`Impl.S` for a structure `S` in
    `Prop`, `ImplGen.implPropStructure`): the checker has no projections for them, since they
    are not structures there. They are written as applications of the projection functions,
    which are implemented; the parameters are those of the type of the projected term. -/
def unfoldPropProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    match x with
    | .proj S i s =>
      let env ← getEnv
      if env.contains (ImplGen.implName S) && (← ImplGen.isPropStructure S) then
        let some info := getStructureInfo? env S | return .continue
        let some fn := info.getProjFn? i | return .continue
        let ty ← Meta.whnf (← Meta.inferType s)
        let .const _ us := ty.getAppFn | return .continue
        return .done (mkAppN (mkConst fn us) (ty.getAppArgs.push s))
      else return .continue
    | _ => return .continue)

/-- Whether `n` or a prefix of it is in `own`: the equations of the recursors of a nested type
    are `ImplAux.Iota.<recursor>.<constructor>` for the auxiliary recursors (`Lean.Syntax.rec_1`
    at `Array.mk`). -/
partial def ownPrefix (own : NameSet) (n : Name) : Bool :=
  if n.isAnonymous then false else own.contains n || ownPrefix own n.getPrefix

/-- The values of the given constants with such projections, in their new form. -/
def propProjOverrides (ns : Array Name) : MetaM (NameMap Expr) := do
  let env ← getEnv
  let mut m : NameMap Expr := {}
  for n in ns do
    -- a projection function itself is implemented, and its value would become a call of itself
    if (← getProjectionFnInfo? n).isSome then continue
    let some v := (match env.find? n with
        | some (.defnInfo d) => some d.value
        | some (.thmInfo t) => some t.value
        | some (.opaqueInfo o) => some o.value
        | _ => none) | continue
    if (v.find? (·.isProj)).isSome then
      let v' ← unfoldPropProjs v
      if v' != v then m := m.insert n v'
  return m

/-- The constants of modules outside the chain that the given constants depend on, apart from
    those in `skip`, with what they depend on in turn. The environment of the export imports
    more than the chain, and a constant that several modules declare for themselves (an equation
    such as `List.drop.eq_def`) is there the version of one of them, possibly outside the chain,
    with the private auxiliary constants of that module. -/
partial def foreignDeps (env : Environment) (inChain : Name → Bool) (skip : NameSet)
    (ns : Array Name) : NameSet := Id.run do
  let mut acc : NameSet := {}
  let mut todo := ns.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    let some ci := env.find? n | continue
    let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for c in used do
      if !inChain c && !isImplName c && !skip.contains c && !acc.contains c && env.contains c then
        acc := acc.insert c
        todo := c :: todo
  return acc

/-- The modules of the chain: what these import, and they themselves. -/
def roots : List Name := [`Init.Data.Nat.MinMax, `Init.Data.Nat.Dvd, `Init.Data.Nat.Lemmas, `Ops]

/-- Modules that come last, without what they import: they import the tools used here. -/
def last : List Name := [`Targets]

def chain (env : Environment) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut mods : Array Name := #[]
  for r in roots do
    (seen, mods) := closure env r seen mods
  return mods ++ last.toArray

end Modules

syntax "#port_modules " str : command

elab_rules : command
  | `(#port_modules $dir:str) => do
    let dir : System.FilePath := dir.getString
    IO.FS.createDirAll dir
    let env0 ← getEnv
    let mods := Modules.chain env0
    -- implementations are written with the module of what they implement; an auxiliary one
    -- with the first module that needs it
    let mut writtenImpl : NameSet := {}
    -- constants of modules outside the chain, written with the first module that needs them
    let chainIdx := mods.filterMap (env0.getModuleIdx? ·)
    let inChain (c : Name) : Bool := match env0.getModuleIdxFor? c with
      | some i => chainIdx.contains i
      | none => true
    let mut writtenForeign : NameSet := {}
    for m in mods do
      let ns := Modules.moduleConsts env0 m
      liftTermElabM <| Modules.generate ns
      let env ← getEnv
      -- the implementation of a constant only with that constant's module
      let own := ns.foldl (·.insert ·) ({} : NameSet)
      let impls := env.constants.fold (init := ({} : NameSet)) fun acc n _ =>
        if Modules.isImplName n && !writtenImpl.contains n then
          let orig := n.replacePrefix `Impl .anonymous
          if (`Impl).isPrefixOf n && env.contains orig && !own.contains orig then acc
          else acc.insert n
        else acc
      let foreign := Modules.foreignDeps env inChain writtenForeign ns
      unless foreign.isEmpty do
        IO.println s!"{m}: from modules outside the chain {foreign.toList}"
      writtenForeign := foreign.foldl (·.insert ·) writtenForeign
      let only := foreign.foldl (·.insert ·) (ns.foldl (·.insert ·) impls)
      -- the equations for operations on numbers, with the module of the operation
      let eqs := natOpEqs.foldl (init := []) fun acc (c, es) => if own.contains c then acc ++ es else acc
      -- how the recursors of implemented types compute, with the module of the type
      let eqs := env.constants.fold (init := eqs) fun acc n _ =>
        if (`ImplAux.Iota).isPrefixOf n && !writtenImpl.contains n && Modules.ownPrefix own (n.replacePrefix `ImplAux.Iota .anonymous)
        then n :: acc else acc
      let overrides ← liftTermElabM <| Modules.propProjOverrides ns
      unless overrides.isEmpty do
        IO.println s!"{m}: projections out of propositions in {overrides.toList.map (·.1)}"
      let written ← dumpToSet env (dir / (m.toString ++ ".sexp")) (ns.toList ++ eqs) [] (some only)
        overrides
      writtenImpl := written.foldl (init := writtenImpl) fun acc n =>
        if Modules.isImplName n then acc.insert n else acc
      IO.println s!"{m}: {ns.size} constants"
    IO.FS.writeFile (dir / "modules.txt") ("\n".intercalate (mods.toList.map (·.toString)) ++ "\n")


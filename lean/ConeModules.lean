/-
The modules of a library on top of Init (Mathlib, a project on it), cut down to what some
theorems need, through their statements and their proofs, for loading as a chain on top of the
modules of Init (`Lean_Init`):

  #port_cone_modules "dir" c₁ c₂ …

writes, for every module outside Init that has a constant in the cone of the `cᵢ`, in the order
of the imports, `dir/<module>.sexp` with the constants of the module that are in the cone, and
`dir/modules.txt` with the modules in that order. As `#port_modules` (`Modules.lean`): the
implementations of inductive types are generated module by module and written with the module of
what they implement; constants that a module needs from a later one are written with it; the
equations of operations on numbers and the computation rules of implemented recursors go with
the module of their constant. The modules of Init are taken to be written already.

  LEAN_PATH=. lean -o ConeModules.olean ConeModules.lean
-/
import ConeExport
open Lean Meta Elab Command

namespace Modules

/-- What the roots depend on, through types and values (proofs too), constructors and recursors
    to their types, structures to their projections. -/
partial def fullCone (env : Environment) (roots : List Name) (ov : NameMap Expr := {}) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used : Array Name := ci.type.getUsedConstants
    -- a replaced proof (`readReplacements`): what replaces it, not what it was
    if let some v := (ov.get? n).orElse fun _ => ci.value? (allowOpaque := true) then
      used := used ++ v.getUsedConstants
    match ci with
    | .inductInfo v =>
      used := used ++ v.ctors.toArray ++ v.all.toArray
      -- a structure with its projections: projections out of implemented propositions are
      -- written as calls of the projection functions (`propProjOverrides`)
      if let some info := getStructureInfo? env n then
        used := used ++ info.fieldInfo.map (·.projFn)
    | .ctorInfo v => used := used.push v.induct
    | .recInfo v => used := used ++ v.all.toArray
    | _ => pure ()
    for u in used do
      unless seen.contains u do todo := todo.push u
  return seen

end Modules

syntax "#port_cone_modules " str ("replacing " str)? (ident <|> str)+ : command

elab_rules : command
  | `(#port_cone_modules $dir:str $[replacing $rf:str]? $ids*) => do
    let dir : System.FilePath := dir.getString
    IO.FS.createDirAll dir
    let env0 ← getEnv
    -- proofs replaced for the export (`Modules.readReplacements`): the replacing constants are
    -- written with the module of what they replace, as constants that it needs from later modules
    let repl ← match rf with
      | some f => Modules.readReplacements env0 f.getString
      | none => pure {}
    let roots ← ids.toList.mapM fun id =>
      match id.raw.isStrLit? with
      | some s => pure (Modules.nameOfString s)
      | none => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
    -- Init, as in the chain: its implementations first, and its modules count as written
    for m in Modules.chain env0 do
      liftTermElabM <| Modules.generate (Modules.moduleConsts env0 m)
    let cone := Modules.fullCone env0 roots repl
    let isInit (m : Name) : Bool := m.getRoot == `Init
    let mut byMod : Std.HashMap Nat (Array Name) := {}
    for n in cone do
      if let some idx := env0.getModuleIdxFor? n then
        let ci? := env0.find? n
        let ok := match ci? with
          | some ci => !ci.isUnsafe && !ci.isPartial
          | none => false
        if ok && !isInit env0.header.moduleNames[idx.toNat]! then
          byMod := byMod.insert idx.toNat ((byMod.getD idx.toNat #[]).push n)
    let mut done : Array ModuleIdx := #[]
    for i in [0:env0.header.moduleNames.size] do
      if isInit env0.header.moduleNames[i]! then done := done.push i
    let mut writtenForeign : NameSet := {}
    let mut mods : Array Name := #[]
    -- implementations and computation rules: the imported ones once (Impl.lean); the generated
    -- ones are the environment's own, few, constants (folding over all of Mathlib's constants
    -- for every module would be most of the time)
    let isImplOrIota (n : Name) : Bool := Modules.isImplName n
    let importedImpl : Array Name := env0.constants.map₁.fold (init := #[]) fun acc n _ =>
      if isImplOrIota n then acc.push n else acc
    -- the auxiliary constants of the implementations (`ImplAux`) that exist now, imported or
    -- generated for Init, are written with the modules of Init (an `Impl.c` is left out
    -- anyway when `c` is not of the module)
    let envInit ← getEnv
    let mut writtenImpl : NameSet :=
      envInit.constants.map₂.foldl (init := importedImpl.foldl (init := {}) fun acc n =>
          if (`ImplAux).isPrefixOf n then acc.insert n else acc)
        fun acc n _ => if (`ImplAux).isPrefixOf n then acc.insert n else acc
    for i in [0:env0.header.moduleNames.size] do
      let some ns0 := byMod.get? i | continue
      let m := env0.header.moduleNames[i]!
      let here := done.push i
      let inChain (c : Name) : Bool := match env0.getModuleIdxFor? c with
        | some j => here.contains j
        | none => true
      let ns := (ns0.qsort (fun a b => a.toString < b.toString)).filter (!writtenForeign.contains ·)
      done := here
      -- a module all of whose constants were written with earlier ones (replacing proofs)
      if ns.isEmpty then continue
      mods := mods.push m
      -- what replaces the proofs of this module's constants, written here
      let replExtra := Modules.replClosure env0 repl
        (fun c => !inChain c && !Modules.isImplName c && !writtenForeign.contains c && env0.contains c)
        ns.toList
      liftTermElabM <| Modules.generate (ns ++ replExtra.toArray.qsort (fun a b => a.toString < b.toString))
      let env ← getEnv
      let own := ns.foldl (·.insert ·) ({} : NameSet)
      let pool : Array Name := env.constants.map₂.foldl (init := importedImpl) fun acc n _ =>
        if isImplOrIota n then acc.push n else acc
      -- an `Impl.c` is written with the module of `c`: `c` is in the cone, or it is a
      -- constructor or recursor of an inductive type in the cone, which is written with its
      -- type (the implementation of a structure's recursor, `Impl.S.rec`, is used wherever `S`
      -- is, although `S.rec` itself is rarely in the cone); `#port_cone` writes them the same way
      let ofCone (c : Name) : Bool := own.contains c ||
        match env.find? c with
        | some (.ctorInfo v) => own.contains v.induct
        | some (.recInfo v) => v.all.any own.contains
        | _ => false
      let impls := pool.foldl (init := ({} : NameSet)) fun acc n =>
        if Modules.isImplName n && !writtenImpl.contains n then
          let orig := n.replacePrefix `Impl .anonymous
          if (`Impl).isPrefixOf n && env.contains orig && !ofCone orig then acc
          else acc.insert n
        else acc
      let foreign := replExtra.foldl (·.insert ·)
        (Modules.foreignDeps env inChain writtenForeign (ns ++ replExtra.toArray))
      writtenForeign := foreign.foldl (·.insert ·) writtenForeign
      let only := foreign.foldl (·.insert ·) (ns.foldl (·.insert ·) impls)
      let eqs := natOpEqs.foldl (init := []) fun acc (c, es) => if own.contains c then acc ++ es else acc
      let eqs := pool.foldl (init := eqs) fun acc n =>
        if (`ImplAux.Iota).isPrefixOf n && !writtenImpl.contains n &&
            Modules.ownPrefix own (n.replacePrefix `ImplAux.Iota .anonymous)
        then n :: acc else acc
      -- projections out of implemented propositions rewritten in everything this file writes:
      -- the module's constants and those written with it from later modules, the replacing
      -- proofs among them (`foreign`)
      let writtenHere := foreign.foldl (·.push ·) ns
      let overrides0 ← liftTermElabM <| Modules.propProjOverrides writtenHere
      let overrides := repl.foldl (init := overrides0) fun acc n v => acc.insert n v
      let tyOverrides ← liftTermElabM <| Modules.propProjTypeOverrides writtenHere
      let written ← dumpToSet env (dir / (m.toString ++ ".sexp")) (ns.toList ++ eqs) [] (some only)
        overrides (typeOverrides := tyOverrides)
      writtenImpl := written.foldl (init := writtenImpl) fun acc n =>
        if Modules.isImplName n then acc.insert n else acc
      IO.println s!"{m}: {ns.size} constants{if foreign.isEmpty then "" else s!", {foreign.size} from later modules"}"
    IO.FS.writeFile (dir / "modules.txt") ("\n".intercalate (mods.toList.map (·.toString)) ++ "\n")
    IO.println s!"{mods.size} modules, cone of {cone.size} constants"

/-
Exporting Lean modules one by one, like theories that import each other.

`#port_modules "dir"` takes the modules that `Modules.roots` import (transitively), in an order
in which every module comes after its imports, followed by `Modules.last`, and writes one file `dir/<module>.sexp` for
each, with the constants that the module declares; and `dir/modules.txt`, the list of the
modules in that order. A constant of another module is only referred to by name.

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
      else if ← ImplGen.isPlainStructure n then
        unless (← getEnv).contains (ImplGen.implName (mkRecName n)) do
          let env ← getEnv
          try ImplGen.implStructRec n
          catch _ => setEnv env

/-- The modules of the chain: what these import, and they themselves. -/
def roots : List Name := [`Init.Data.Nat.MinMax, `Init.Data.Nat.Dvd, `Ops]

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
      let only := ns.foldl (·.insert ·) impls
      -- the equations for operations on numbers, with the module of the operation
      let eqs := natOpEqs.foldl (init := []) fun acc (c, es) => if own.contains c then acc ++ es else acc
      -- how the recursors of implemented types compute, with the module of the type
      let eqs := env.constants.fold (init := eqs) fun acc n _ =>
        if (`ImplAux.Iota).isPrefixOf n && own.contains (n.replacePrefix `ImplAux.Iota .anonymous)
        then n :: acc else acc
      let written ← dumpToSet env (dir / (m.toString ++ ".sexp")) (ns.toList ++ eqs) [] (some only)
      writtenImpl := written.foldl (init := writtenImpl) fun acc n =>
        if Modules.isImplName n then acc.insert n else acc
      IO.println s!"{m}: {ns.size} constants"
    IO.FS.writeFile (dir / "modules.txt") ("\n".intercalate (mods.toList.map (·.toString)) ++ "\n")


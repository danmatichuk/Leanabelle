/-
A few declarations with everything they depend on, from all modules of the chain, as one
module file: for checking them on their own, on top of `CIC_Port`, without loading the chain.

`#port_cone "file" c₁ c₂ …` writes the constants `cᵢ` and what they depend on, with the
implementations (`Impl.lean`, generated ones as in `#port_modules`), projections out of
implemented propositions rewritten, the equations of all operations on numbers, and how the
recursors of the types that are reached compute (`ImplAux.Iota`). The loader takes the file
like a module; with `lean_skip_proofs` and the names in `lean_check_names`, only those are
checked with their proofs, and the rest is taken as statements.

  LEAN_PATH=. lean -o ConeExport.olean ConeExport.lean
  then, in a file that imports it:  #port_cone "../export/cone.sexp" List.get?Internal._sparseCasesOn_1
-/
import Modules
open Lean Meta Elab Command

namespace Modules

/-- The cone of the roots, with the equations and computation rules that it needs. -/
partial def coneWithEqs (env : Environment) (roots : List Name) : List Name × NameSet := Id.run do
  let eqs := natOpEqs.foldl (init := []) fun acc (_, es) => acc ++ es
  let mut names := roots ++ eqs
  let mut reach := ImplGen.cone env names
  let mut changed := true
  while changed do
    changed := false
    let iotas := env.constants.fold (init := ([] : List Name)) fun acc n _ =>
      if (`ImplAux.Iota).isPrefixOf n && !names.contains n then
        let c := n.replacePrefix `ImplAux.Iota .anonymous
        -- `ImplAux.Iota.<ctor>`, or `ImplAux.Iota.<rec>.<ctor>`: some prefix is reached
        let rec pre (m : Name) : Bool :=
          if reach.contains m then true
          else match m with
            | .str p _ => pre p
            | .num p _ => pre p
            | .anonymous => false
        if pre c then n :: acc else acc
      else acc
    unless iotas.isEmpty do
      names := names ++ iotas
      reach := ImplGen.cone env names
      changed := true
  return (names, reach)

end Modules

syntax "#port_cone " str ident+ : command

elab_rules : command
  | `(#port_cone $path:str $ids:ident*) => do
    let env0 ← getEnv
    -- the implementations, module by module, as for the chain
    for m in Modules.chain env0 do
      liftTermElabM <| Modules.generate (Modules.moduleConsts env0 m)
    let env ← getEnv
    let roots ← ids.toList.mapM fun (id : TSyntax `ident) =>
      liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
    let (names, reach) := Modules.coneWithEqs env roots
    let overrides ← liftTermElabM <| Modules.propProjOverrides (reach.toList.toArray)
    -- everything may be written; what is written is what the names reach
    let only := env.constants.fold (init := ({} : NameSet)) fun acc n _ => acc.insert n
    let written ← dumpToSet env path.getString names [] (some only) overrides
    IO.println s!"{written.size} constants for {roots}"

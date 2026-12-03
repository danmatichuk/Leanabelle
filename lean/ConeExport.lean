/-
A few declarations, to be checked with their proofs on top of exactly what they need, from all
modules of the chain: on top of `CIC_Port`, without loading the chain.

`#port_cone "base" "target" c₁ c₂ …` writes two module files:
- `base`: what the `cᵢ` depend on, with the implementations (`Impl.lean`, generated ones as in
  `#port_modules`), projections out of implemented propositions rewritten, the equations of all
  operations on numbers, and how the recursors of the types that are reached compute
  (`ImplAux.Iota`). Every theorem in it is written by its statement (a placeholder for the
  proof), and what only proofs refer to is left out.
- `target`: the `cᵢ` themselves, with their proofs, referring to `base` by name.

The base is loaded without proofs (`lean_skip_proofs`) and with `lean_keep_all`, the target on
top of it with proofs, as a module of the chain would be:

  declare [[lean_skip_proofs = true, lean_keep_all = true]]
  local_setup \<open>Lean_Module.load \<^binding>\<open>Base\<close> "…/base.sexp"\<close>
  declare [[lean_skip_proofs = false, lean_keep_all = false]]
  local_setup \<open>Lean_Module.load \<^binding>\<open>Target\<close> "…/target.sexp"\<close>

  LEAN_PATH=. lean -o ConeExport.olean ConeExport.lean
  then, in a file that imports it:  #port_cone "C:/…/base.sexp" "C:/…/target.sexp" Name
  (a name can also be given as a string, for private names: "_private.M.0.c")
-/
import Modules
open Lean Meta Elab Command

namespace Modules

/-- What the given constants depend on, where a theorem that is not one of the checked ones is
    followed by its statement only: its proof is not checked, so what only the proof refers to
    is not needed. -/
partial def stmtCone (env : Environment) (checked : NameSet) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    match ci with
    | .thmInfo t => if checked.contains n then used := used ++ t.value.getUsedConstants
    | _ => if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if let .inductInfo iv := ci then used := used ++ iv.ctors.toArray
    todo := used.toList ++ todo
  return seen

/-- The cone of the roots, with the equations and computation rules that it needs. -/
partial def coneWithEqs (env : Environment) (roots : List Name) : List Name × NameSet := Id.run do
  let checked := roots.foldl (·.insert ·) ({} : NameSet)
  let eqs := natOpEqs.foldl (init := []) fun acc (_, es) => acc ++ es
  -- the constants that the model of the checker has as a group (Lean_Module: acc_names,
  -- quot_names, pempty_names) are taken only when all of the group is there
  let groups := [``Quot.ind, ``Quot.sound, ``Acc.rec, ``PEmpty.rec]
  let mut names := roots ++ eqs ++ groups
  let mut reach := stmtCone env checked names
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
      reach := stmtCone env checked names
      changed := true
  return (names, reach)

end Modules

/-- A name written as a string, `a.b.0.c`: a component of digits is a number (private names). -/
def Modules.nameOfString (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun n c =>
    if !c.isEmpty && c.all Char.isDigit then .num n c.toNat! else .str n c

syntax "#port_cone " str str (ident <|> str)+ : command

elab_rules : command
  | `(#port_cone $base:str $target:str $ids*) => do
    let env0 ← getEnv
    -- the implementations, module by module, as for the chain
    for m in Modules.chain env0 do
      liftTermElabM <| Modules.generate (Modules.moduleConsts env0 m)
    let roots ← ids.toList.mapM fun id =>
      match id.raw.isStrLit? with
      | some s => pure (Modules.nameOfString s)
      | none => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
    -- and those of the inductive types of the cone outside the chain (a library on top of Init,
    -- such as Mathlib), module by module in the order of the imports
    let env1 ← getEnv
    let cone0 := Modules.stmtCone env1 (roots.foldl (·.insert ·) {}) roots
    let mut byMod : Std.HashMap Nat (Array Name) := {}
    -- and last those of the file itself (a test, with types of its own)
    let mut here : Array Name := #[]
    for n in cone0 do
      if let some (.inductInfo _) := env1.find? n then
        unless env1.contains (ImplGen.implName n) do
          if let some idx := env1.getModuleIdxFor? n then
            byMod := byMod.insert idx.toNat ((byMod.getD idx.toNat #[]).push n)
          else
            here := here.push n
    for i in [0:env1.header.moduleNames.size] do
      if let some ns := byMod.get? i then
        liftTermElabM <| Modules.generate (ns.qsort (fun a b => a.toString < b.toString))
    liftTermElabM <| Modules.generate (here.qsort (fun a b => a.toString < b.toString))
    let env ← getEnv
    -- an inductive type is written with its constructors and recursor, which are checked too
    -- and a constant with an implementation is written with it (`Impl.c`), as in the chain
    let members := (roots.flatMap fun n =>
      match env.find? n with
      | some (.inductInfo iv) =>
        -- a structure with its projections, which the implementation of the recursor uses
        let projs := match getStructureInfo? env n with
          | some info => info.fieldInfo.toList.map (·.projFn)
          | none => []
        n :: iv.ctors ++ [mkRecName n] ++ projs
      | _ => [n]).flatMap fun n =>
        if env.contains (ImplGen.implName n) then [n, ImplGen.implName n] else [n]
    let checked := members.foldl (·.insert ·) ({} : NameSet)
    let (names, reach) := Modules.coneWithEqs env roots
    let overrides ← liftTermElabM <| Modules.propProjOverrides (reach.toList.toArray)
    let tyOverrides ← liftTermElabM <| Modules.propProjTypeOverrides (reach.toList.toArray)
    -- the dependencies: what the checked ones refer to, and the equations and rules, all
    -- theorems by their statements
    let direct := members.foldl (init := ([] : List Name)) fun acc n =>
      match env.find? n with
      | some ci =>
        let used := ci.type.getUsedConstants ++
          ((((overrides.get? n).orElse fun _ => ci.value? (allowOpaque := true)).map
            (·.getUsedConstants)).getD #[])
        acc ++ used.toList
      | none => acc
    let depRoots := (direct ++ names).filter (!checked.contains ·)
    let all := env.constants.fold (init := ({} : NameSet)) fun acc n _ =>
      if checked.contains n then acc else acc.insert n
    let w1 ← dumpToSet env base.getString depRoots [] (some all) overrides (some {})
      (typeOverrides := tyOverrides)
    -- the checked ones, with their proofs, referring to the dependencies by name
    let w2 ← dumpToSet env target.getString members [] (some checked) overrides (some checked)
      (typeOverrides := tyOverrides)
    IO.println s!"{w1.size} dependencies, {w2.size} to check: {roots}"

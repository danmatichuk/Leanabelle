/-
A slice of a module, for trying the module loader without loading a whole module.

`#port_sample "file" M c₁ c₂ …` writes the constants `cᵢ` of the module `M` with what they depend
on within `M`, and the implementations, in the form of a module file (`Modules.lean`).

The slice below takes one of each kind of thing from `Init.Prelude`: a structure with its
recursor, a structure in `Prop`, an inductive predicate, `Bool` and `Decidable`, definitions by
recursion, theorems, `funext`; and two things that are expected to be left out, a function on
lists and a declaration that takes too long to check.

  LEAN_PATH=. lean ModuleSample.lean      (writes ../export/prelude_sample.sexp)
-/
import Modules
open Lean Meta Elab Command

syntax "#port_sample " str ident ident* : command

elab_rules : command
  | `(#port_sample $path:str $m:ident $ids:ident*) => do
    let env0 ← getEnv
    let ns := Modules.moduleConsts env0 m.getId
    liftTermElabM <| Modules.generate ns
    let env ← getEnv
    let own := ns.foldl (·.insert ·) ({} : NameSet)
    let impls := env.constants.fold (init := ({} : NameSet)) fun acc n _ =>
      if Modules.isImplName n then
        let orig := n.replacePrefix `Impl .anonymous
        if (`Impl).isPrefixOf n && env.contains orig && !own.contains orig then acc
        else acc.insert n
      else acc
    let only := ns.foldl (·.insert ·) impls
    let roots ← ids.toList.mapM fun (id : TSyntax `ident) =>
      liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
    -- the equations for the operations on numbers that the slice has
    let reach := ImplGen.cone env roots
    let eqs := natOpEqs.foldl (init := []) fun acc (c, es) =>
      if own.contains c && reach.contains c then acc ++ es else acc
    let eqs := env.constants.fold (init := eqs) fun acc n _ =>
      if (`ImplAux.Iota).isPrefixOf n then
        let c := n.replacePrefix `ImplAux.Iota .anonymous
        if own.contains c && reach.contains c then n :: acc else acc
      else acc
    let written ← dumpToSet env path.getString (roots ++ eqs) [] (some only)
    IO.println s!"{written.size} constants"

#port_sample "../export/prelude_sample.sexp" Init.Prelude
  Prod.casesOn And.casesOn Nat.le_trans Nat.lt_irrefl Decidable.decide instDecidableEqNat
  Nat.sub Nat.pred_le_pred Eq.mpr funext absurd Or.elim instLTNat Nat.le_antisymm
  List.length UInt32.ofNatLT Nat.decLe Char.ofNat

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
      if ImplGen.primitives.contains n then
        ImplGen.primitiveEqs n
      else if ← ImplGen.isPropStructure n then
        let env ← getEnv
        try ImplGen.implPropStructure n
        catch _ => setEnv env
      else if ← ImplGen.isPropSingle n then
        let env ← getEnv
        try ImplGen.implPropSingle n
        catch e =>
          setEnv env
          IO.println s!"no implementation for {n}: {← e.toMessageData.toString}"
      else if ← ImplGen.isEqLike n then
        let env ← getEnv
        try ImplGen.implEqLike n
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
      else if ← ImplGen.isFamily n then
        let env ← getEnv
        try ImplGen.implFamily n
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
      else match ← propProjByRec S i s with
        | some r => return .done r
        | none => return .continue
    | _ => return .continue)
where
  /-- A projection out of another proposition with one constructor (`Exists`), of a field that is
      a proof after fields that are proofs: by the recursor into `Prop`,
      `S.rec (motive := fun _ => Tᵢ) (fun fs => fᵢ) s`, where in `Tᵢ` the earlier fields are their
      projections in the same way. That the field there is of type `Tᵢ` is proof irrelevance. -/
  propProjByRec (S : Name) (i : Nat) (s : Expr) : MetaM (Option Expr) := do
    let some (.inductInfo ind) := (← getEnv).find? S | return none
    let [ctor] := ind.ctors | return none
    if ind.numIndices != 0 then return none
    let ty ← Meta.whnf (← Meta.inferType s)
    unless ty.getAppFn.isConstOf S do return none
    unless ← Meta.isProp ty do return none
    let us := ty.getAppFn.constLevels!
    let ps := ty.getAppArgs.extract 0 ind.numParams
    let ci ← getConstInfo ctor
    let cty ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) ps
    let recC ← getConstInfo (mkRecName S)
    -- a recursor into `Prop` only has no universe parameter for its motive
    let recUs := if recC.levelParams.length == ind.levelParams.length then us else Level.zero :: us
    Meta.forallTelescope cty fun fs _ => do
      if fs.size ≤ i then return none
      let mut projs : Array Expr := #[]
      for j in [0:i + 1] do
        let Tj := (← Meta.inferType fs[j]!).replaceFVars (fs.extract 0 j) projs
        unless ← Meta.isProp Tj do return none
        let motive := mkLambda `x .default ty Tj
        let minor ← Meta.mkLambdaFVars fs fs[j]!
        projs := projs.push (mkAppN (.const recC.name recUs) (ps ++ #[motive, minor, s]))
      return some projs[i]!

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

/-- The statements of the given constants with such projections, in their new form: a statement
    can have them too (`List.pmap_attach`, with `h.1` of `h : ∃ h : a ∈ l, p ⟨a, h⟩`), and its
    proof, rewritten, then has the rewritten statement. -/
def propProjTypeOverrides (ns : Array Name) : MetaM (NameMap Expr) := do
  let env ← getEnv
  let mut m : NameMap Expr := {}
  for n in ns do
    if (← getProjectionFnInfo? n).isSome then continue
    let some ci := env.find? n | continue
    match ci with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ =>
      if (ci.type.find? (·.isProj)).isSome then
        let t' ← unfoldPropProjs ci.type
        if t' != ci.type then m := m.insert n t'
    | _ => pure ()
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
def roots : List Name := [`Init.Data.Nat.MinMax, `Init.Data.Nat.Dvd, `Init.Data.Nat.Lemmas,
  `Init.Data.List.Lemmas, `Init.Data.Array.Lemmas, `Init.Data.Int.DivMod.Lemmas, `Init.Data.Fin.Lemmas,
  `Init.Data.UInt.Basic, `Init.Data.List.Sort.Lemmas, `Init.Data.Vector.Lemmas, `Ops,
  `Init.Data.Ord.Basic, `Init.Data.Int.LemmasAux, `Init.Data.BitVec.Bootstrap,
  `Init.Control, `Init.WFComputable, `Init.Data.Nat.Div, `Init.Data.Nat.Coprime,
  `Init.Data.Nat.Bitwise, `Init.Data.Nat.Control, `Init.Data.Nat.Power2.Basic,
  `Init.Data.Nat.Internal.SOM, `Init.Data.Nat.Lcm, `Init.Data.Order.ClassesExtra,
  `Init.Data.Nat.Fold, `Init.Data.Fin.Bitwise, `Init.Data.AC, `Init.Data.OfScientific.Basic,
  `Init.Data.ByteArray.Basic, `Init.Data.Array.Extract, `Init.Data.Hashable,
  `Init.Grind.Module.Basic, `Init.Data.Int.Bitwise.Lemmas, `Init.System.Platform,
  `Init.Data.Nat.Sqrt.Basic, `Init.Data.Ord.Array, `Init.Data.Int.DivMod.Pow,
  `Init.Data.Fin.Iterate, `Init.Data.BitVec.Decidable, `Init.Data.Fin.OverflowAware,
  `Init.Grind.Cases, `Init.Grind.Propagator, `Init.Grind.Offset, `Init.Grind.Ordered.Order,
  `Init.Grind.ToInt, `Init.Grind.Ext, `Init.Grind.AC, `Init.Grind.Injective, `Init.Grind.Lint,
  `Init.Grind.Config, `Init.Data.Int.OfNat, `Init.Data.Iterators.PostconditionMonad,
  `Init.Data.Iterators.Consumers.Access, `Init.Data.Iterators.Lemmas.Basic,
  `Init.Data.List.SplitOn.Basic, `Init.Data.LawfulHashable, `Init.Data.List.Lex,
  `Init.Data.Range.Basic, `Init.Data.Slice.Basic, `Init.Data.Iterators.ToIterator,
  `Init.Data.Slice.Notation, `Init.Data.List.Nat.Pairwise, `Init.Data.List.Nat.Sublist,
  `Init.Data.List.Nat.Perm, `Init.Data.List.Int.Sum, `Init.Data.List.Int.Prod,
  `Init.Data.List.Sort.Impl, `Init.Data.List.Scan.Basic, `Init.Data.List.ControlImpl,
  `Init.Data.Array.QSort.Basic, `Init.Data.Array.BinSearch, `Init.Data.Array.InsertionSort,
  `Init.Data.Array.Mem, `Init.Data.Array.BasicAux, `Init.Data.Array.TakeDrop,
  `Init.Data.Array.FinRange, `Init.Data.Array.Lex.Basic, `Init.Data.Array.Zip,
  `Init.Data.Array.Erase, `Init.Data.Iterators.Lemmas.Consumers.Monadic,
  `Init.Data.Iterators.Consumers.Monadic, `Init.Data.Iterators.Combinators.Monadic.Take,
  `Init.Data.Float.Model.Unpacked.Sign, `Init.Data.Float.Model.Format.Basic, `Init.Data.Fin.Log2,
  `Init.Data.Fin.MinMax, `Init.Data.Option.Coe, `Init.Data.Option.Monadic,
  `Init.Data.Option.Function, `Init.Data.Format.Macro, `Init.Data.Queue, `Init.Data.Sum.Basic,
  `Init.Data.Subtype.OrderExtra, `Init.Data.Erased, `Init.Data.ULift, `Init.Data.PLift,
  `Init.Data.Vector.Attach, `Init.Data.Vector.Count, `Init.Data.Vector.DecidableEq,
  `Init.Data.Vector.InsertIdx, `Init.Data.Vector.Nat,
  `Init.Data.Iterators.Combinators.Monadic.Append, `Init.Data.Iterators.Combinators.Monadic.Attach,
  `Init.Data.Iterators.Internal, `Init.Data.Range.Polymorphic.Int, `Init.While, `Init.Dynamic,
  `Init.ShareCommon, `Init.Guard, `Init.SizeOfLemmas, `Init.MacroTrace, `Init.Sym.Simp.SimprocDSL,
  `Init.Sym.DSimp.DSimprocDSL, `Init.Internal.Order.Tactic, `Init.Try, `Init.Task,
  `Init.MethodSpecsSimp, `Init.LetFun,
  `Init.Data.Nat.Power2.Lemmas, `Init.Data.Nat.Internal, `Init.Data.Nat.Compare,
  `Init.Data.Int.Gcd, `Init.Data.String.PosRaw, `Init.Data.ByteArray.Lemmas,
  `Init.Grind.Ring.Basic, `Init.Data.Nat.Sqrt.Lemmas, `Init.Data.Order.Ord, `Init.Data.Int.DivMod,
  `Init.Grind.Ordered.Module, `Init.Grind.Homo.Fin, `Init.Grind.Homo.Extra,
  `Init.Data.Iterators.Combinators.Monadic.FilterMap,
  `Init.Data.Iterators.Lemmas.Consumers.Collect, `Init.Data.List.SplitOn.Lemmas,
  `Init.Data.Range.Lemmas, `Init.Data.Slice.Operations, `Init.Data.List.Nat, `Init.Data.List.Int,
  `Init.Data.List.Sort, `Init.Data.List.Scan.Lemmas, `Init.Data.Int.Bitwise,
  `Init.Data.Int.Compare, `Init.Data.Array.QSort, `Init.Data.Array.Perm, `Init.Data.Array.Range,
  `Init.Data.Array.Int, `Init.Data.Iterators.Lemmas.Consumers.Access, `Init.Data.Slice.List.Basic,
  `Init.Data.Iterators.Combinators.Take, `Init.Data.Iterators.Lemmas.Combinators.Monadic.Take,
  `Init.Data.UInt.Log2, `Init.Data.Option, `Init.Data.Sum.Lemmas, `Init.Data.Subtype,
  `Init.Data.Vector.MapIdx, `Init.Data.Vector.Zip, `Init.Data.Vector.Monadic,
  `Init.Data.Vector.Erase, `Init.Data.Vector.Extract, `Init.Data.Vector.Find,
  `Init.Data.Iterators.Combinators.Append, `Init.Data.Iterators.Combinators.Monadic.ULift,
  `Init.Data.Iterators.Lemmas.Combinators.Monadic.Append, `Init.Data.Iterators.Combinators.Attach,
  `Init.Data.Iterators.Lemmas.Combinators.Monadic.Attach, `Init.Data.Range.Polymorphic.Map,
  `Init.Data.Nat.Power2.Bitwise, `Init.Data.Nat.Power2, `Init.Data.Int.Cooper,
  `Init.Data.Int.Linear, `Init.Data.String.Defs, `Init.Data.Int.Repr, `Init.Data.ToString.Extra,
  `Init.Data.Rat.Basic, `Init.Data.Rat.Lemmas, `Init.Grind.Ring.Field,
  `Init.Grind.Ring.OfScientific, `Init.Grind.Norm, `Init.Data.BitVec.Lemmas,
  `Init.Data.UInt.Lemmas, `Init.Data.Char.Lemmas, `Init.Data.UInt.Bitwise,
  `Init.Data.String.Decode, `Init.Data.String.Basic, `Init.Data.String.Length,
  `Init.Data.Nat.ToString, `Init.Data.Nat.Sqrt, `Init.Data.Order.FactoriesExtra,
  `Init.Data.Order.LemmasExtra, `Init.Data.Order.PackageFactories, `Init.Data.Nat.Package,
  `Init.Data.Nat, `Init.Data.BitVec.Folds, `Init.Data.BitVec.Bitblast, `Init.Data.BitVec,
  `Init.Data.Char.Order, `Init.Grind.Lemmas, `Init.Grind.PP, `Init.Grind.Ordered.Ring,
  `Init.Grind.Ring.Envelope, `Init.GrindInstances.Ring.Int, `Init.Grind.Ring.CommSolver,
  `Init.Grind.Ring.CommSemiringAdapter, `Init.Grind.Ring, `Init.Grind.Module.Envelope,
  `Init.Grind.Module.OfNatModule, `Init.Grind.Ordered.Linarith, `Init.Grind.Module.NatModuleNorm,
  `Init.Grind.Module, `Init.Grind.Ordered.Field, `Init.Grind.Ordered.Int,
  `Init.GrindInstances.Ring.Rat, `Init.Grind.Ordered.Rat, `Init.Grind.Ordered, `Init.Grind.Order,
  `Init.Grind.FieldNormNum, `Init.Grind.Homo.BitVec, `Init.Data.SInt.Basic, `Init.Data.SInt.Lemmas,
  `Init.Data.SInt.Bitwise, `Init.Grind.Homo.UInt8, `Init.Grind.Homo.UInt16,
  `Init.Grind.Homo.UInt32, `Init.Grind.Homo.UInt64, `Init.Grind.Homo.USize, `Init.Grind.Homo.Int8,
  `Init.Grind.Homo.Int16, `Init.Grind.Homo.Int32, `Init.Grind.Homo.Int64, `Init.Grind.Homo.ISize,
  `Init.Grind.Homo, `Init.Grind, `Init.Data.Char.Ordinal, `Init.Data.Char,
  `Init.Data.String.OrderInstances, `Init.Data.String.Lemmas.Basic, `Init.Data.String.FindPos,
  `Init.Data.String.Lemmas.Order, `Init.Data.String.Lemmas.FindPos,
  `Init.Data.String.Lemmas.IsEmpty, `Init.Data.String.Lemmas.Splits, `Init.Data.String.Termination,
  `Init.Data.String.Pattern.Basic, `Init.Data.String.Pattern.Pred, `Init.Data.String.Pattern.Char,
  `Init.Data.String.Pattern.String, `Init.Data.String.Pattern,
  `Init.Data.Iterators.Combinators.FilterMap, `Init.Data.String.ToSlice,
  `Init.Data.String.Subslice, `Init.Data.String.Iter.Basic, `Init.Data.String.Iterate,
  `Init.Data.String.Slice, `Init.Data.String.Search, `Init.Data.String.Extra,
  `Init.Data.String.Modify, `Init.Data.String.Iterator, `Init.Data.String.Lemmas.Modify,
  `Init.Data.String.Lemmas.Pattern.Memcmp, `Init.Data.String.Lemmas.Slice,
  `Init.Data.String.Lemmas.Search, `Init.Data.String.Lemmas.Pattern.Basic,
  `Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap,
  `Init.Data.Iterators.Lemmas.Consumers.Loop, `Init.Data.Iterators.Lemmas.Combinators.FilterMap,
  `Init.Data.String.Lemmas.Iterate, `Init.Data.String.Lemmas.Pattern.Pred,
  `Init.Data.String.Lemmas.Pattern.Char, `Init.Data.String.Lemmas.Intercalate,
  `Init.Data.String.Lemmas.Pattern.String.Basic,
  `Init.Data.String.Lemmas.Pattern.String.ForwardPattern,
  `Init.Data.String.Lemmas.Pattern.String.ForwardSearcher, `Init.Data.String.Lemmas.Pattern.String,
  `Init.Data.String.Lemmas.Pattern.Split.Basic, `Init.Data.String.Lemmas.Pattern.Split.Pred,
  `Init.Data.String.Lemmas.Pattern.Split.Char, `Init.Data.String.Lemmas.Pattern.Split,
  `Init.Data.String.Lemmas.Pattern.Find.Basic, `Init.Data.String.Lemmas.Pattern.Find.Char,
  `Init.Data.String.Lemmas.Pattern.Find.Pred, `Init.Data.String.Lemmas.Pattern.Find.String,
  `Init.Data.String.Lemmas.Pattern.Find, `Init.Data.String.Substring, `Init.Data.String.TakeDrop,
  `Init.Data.String.Lemmas.Pattern.TakeDrop.Basic, `Init.Data.String.Lemmas.Pattern.TakeDrop.Char,
  `Init.Data.String.Lemmas.Pattern.TakeDrop.Pred, `Init.Data.String.Lemmas.Pattern.TakeDrop.String,
  `Init.Data.String.Lemmas.Pattern.TakeDrop, `Init.Data.String.Lemmas.Pattern,
  `Init.Data.String.Iter.Intercalate, `Init.Data.String.Lemmas.Iter,
  `Init.Data.String.Lemmas.Hashable, `Init.Data.String.Lemmas.TakeDrop,
  `Init.Data.String.Lemmas.StringOrder, `Init.Data.String.Lemmas.Length, `Init.Data.String.Lemmas,
  `Init.Data.Range, `Init.Data.Array.Subarray, `Init.Data.Slice.Array.Basic, `Init.Data.Stream,
  `Init.Data.String.Stream, `Init.Data.String.Legacy, `Init.Data.String.Iter,
  `Init.Data.String.Hashable, `Init.Data.String, `Init.Data.Order.Opposite,
  `Init.Data.Order.MinMaxOn, `Init.Data.List.MinMaxOn, `Init.Data.List.MinMaxIdx,
  `Init.Data.List.Scan, `Init.Data.List.SplitOn, `Init.Data.List, `Init.Data.Int.ToString,
  `Init.Data.Int.Package, `Init.Data.Int, `Init.Data.Range.Polymorphic.Lemmas,
  `Init.Data.Range.Polymorphic.NatLemmas, `Init.Data.Array.Lex.Lemmas, `Init.Data.Array.Lex,
  `Init.Data.Array.Subarray.Split, `Init.Data.Slice.Array.Iterator,
  `Init.Data.Iterators.Lemmas.Consumers, `Init.Data.Slice.InternalLemmas, `Init.Data.Slice.Lemmas,
  `Init.Data.Iterators.Consumers.Stream, `Init.Data.Iterators.Consumers,
  `Init.Data.Iterators.Producers.Monadic.List, `Init.Data.Iterators.Producers.List,
  `Init.Data.Slice.List.Iterator, `Init.Data.Iterators.Lemmas.Combinators.Take,
  `Init.Data.Iterators.Lemmas.Producers.Monadic.List, `Init.Data.Iterators.Lemmas.Producers.List,
  `Init.Data.Slice.List.Lemmas, `Init.Data.Slice.Array.Lemmas, `Init.Data.Slice.Array,
  `Init.Data.Array.Sort.Basic, `Init.Data.Array.Sort.Lemmas, `Init.Data.Array.Sort,
  `Init.Data.Array, `Init.Data.ByteArray.Extra, `Init.Data.ByteArray,
  `Init.Data.Float.Model.Unpacked.Basic, `Init.Data.Float.Model.Unpacked.Pack.Basic,
  `Init.Data.Float.Model.Format.Valid, `Init.Data.Float.Model.Unpacked.Pack.Lemmas,
  `Init.Data.Float.Model.Unpacked.Round, `Init.Data.Float.Model.Unpacked.Operations.Add,
  `Init.Data.Float.Model.Unpacked.Operations.Mul, `Init.Data.Float.Model.Unpacked.Operations.Sub,
  `Init.Data.Float.Model.Unpacked.Operations.Div, `Init.Data.Float.Model.Unpacked.Operations.Sqrt,
  `Init.Data.Float.Model.Unpacked.Operations.Fma,
  `Init.Data.Float.Model.Unpacked.Operations.Compare,
  `Init.Data.Float.Model.Unpacked.Operations.Sign,
  `Init.Data.Float.Model.Unpacked.Operations.Status,
  `Init.Data.Float.Model.Unpacked.Operations.OfNat,
  `Init.Data.Float.Model.Unpacked.Operations.ToNat,
  `Init.Data.Float.Model.Unpacked.Operations.OfScientific,
  `Init.Data.Float.Model.Unpacked.Operations, `Init.Data.Float.Model.Float, `Init.Data.Float.Float,
  `Init.Data.FloatArray.Basic, `Init.Data.FloatArray, `Init.Data.Fin.Package, `Init.Data.Fin,
  `Init.Data.UInt.IntToBitVec, `Init.Data.Ord.UInt, `Init.Data.UInt.Package, `Init.Data.UInt,
  `Init.Data.SInt.Float, `Init.Data.Float.Model.Float32, `Init.Data.Float.Float32,
  `Init.Data.SInt.Float32, `Init.Data.SInt.IntToBitVec, `Init.Data.Ord.SInt,
  `Init.Data.SInt.Package, `Init.Data.SInt, `Init.Data.Float.Model.Format,
  `Init.Data.Float.Model.Unpacked.Pack, `Init.Data.Float.Model.Unpacked, `Init.Data.Float.Model,
  `Init.Data.Float, `Init.Data.Ord.BitVec, `Init.Data.Ord.String, `Init.Data.Ord.Vector,
  `Init.Data.Ord, `Init.System.IOError, `Init.System.FilePath, `Init.System.IO, `Init.Data.Random,
  `Init.Data.ToString.Name, `Init.Data.ToString, `Init.Data.OfScientific,
  `Init.Data.Format.Instances, `Init.Data.Format.Syntax, `Init.Data.Format, `Init.Data.Sum,
  `Init.Data.Vector.Lex, `Init.Data.Vector.OfFn, `Init.Data.Vector.Range,
  `Init.Data.Vector.FinRange, `Init.Data.Vector.Perm, `Init.Data.Vector.Algebra,
  `Init.Data.Vector.Stream, `Init.Data.Vector.Int, `Init.Data.Vector,
  `Init.Data.Iterators.Producers.Monadic, `Init.Data.Iterators.Producers,
  `Init.Data.Iterators.Combinators.Monadic.FlatMap, `Init.Data.Iterators.Combinators.Monadic,
  `Init.Data.Iterators.Combinators.FlatMap, `Init.Data.Iterators.Combinators.ULift,
  `Init.Data.Iterators.Combinators, `Init.Data.Iterators.Lemmas.Combinators.Append,
  `Init.Data.Iterators.Lemmas.Combinators.Attach,
  `Init.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap,
  `Init.Data.Iterators.Lemmas.Combinators.Monadic.ULift,
  `Init.Data.Iterators.Lemmas.Combinators.Monadic, `Init.Data.Iterators.Lemmas.Combinators.FlatMap,
  `Init.Data.Iterators.Lemmas.Combinators.ULift, `Init.Data.Iterators.Lemmas.Combinators,
  `Init.Data.Iterators.Lemmas.Producers.Monadic, `Init.Data.Iterators.Lemmas.Producers,
  `Init.Data.Iterators.Lemmas, `Init.Data.Iterators, `Init.Data.Range.Polymorphic.Stream,
  `Init.Data.Range.Polymorphic.Fin, `Init.Data.Range.Polymorphic.Char,
  `Init.Data.Range.Polymorphic.BitVec, `Init.Data.Range.Polymorphic.UInt,
  `Init.Data.Range.Polymorphic.Internal.SignedBitVec, `Init.Data.Range.Polymorphic.SInt,
  `Init.Data.Range.Polymorphic.IntLemmas, `Init.Data.Range.Polymorphic.GetElemTactic,
  `Init.Data.Range.Polymorphic, `Init.Data.Slice.List, `Init.Data.Slice, `Init.Data.Order,
  `Init.Data.Rat, `Init.Data.Dyadic.Basic, `Init.Data.Dyadic.Instances, `Init.Data.Dyadic.Round,
  `Init.Data.Dyadic.Inv, `Init.Data.Dyadic, `Init.Data, `Init.System.Uri, `Init.System.Promise,
  `Init.System.CancelToken, `Init.System, `Init.Simproc, `Init.CbvSimproc,
  `Init.GrindInstances.Ring.Nat, `Init.GrindInstances.Ring.UInt, `Init.GrindInstances.Ring.SInt,
  `Init.GrindInstances.Ring.Fin, `Init.GrindInstances.Ring.BitVec, `Init.GrindInstances.Ring,
  `Init.GrindInstances.Nat, `Init.GrindInstances, `Init.Sym.Lemmas, `Init.Sym,
  `Init.Internal.Order.Basic, `Init.Internal.Order.Lemmas, `Init.Internal.Order.MonadTail,
  `Init.Internal.Order.While, `Init.Internal.Order, `Init.Internal, `Init]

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
    -- constants of modules outside the chain, or of a module of the chain that comes later
    -- (a private auxiliary constant that another module realized first), written with the first
    -- module that needs them; that later module then does not write them again
    let mut done : Array ModuleIdx := #[]
    let mut writtenForeign : NameSet := {}
    for m in mods do
      let here := done ++ (env0.getModuleIdx? m).toArray
      let inChain (c : Name) : Bool := match env0.getModuleIdxFor? c with
        | some i => here.contains i
        | none => true
      let ns := (Modules.moduleConsts env0 m).filter (!writtenForeign.contains ·)
      done := here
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
      let tyOverrides ← liftTermElabM <| Modules.propProjTypeOverrides ns
      unless tyOverrides.isEmpty do
        IO.println s!"{m}: projections out of propositions in the statements of {tyOverrides.toList.map (·.1)}"
      let written ← dumpToSet env (dir / (m.toString ++ ".sexp")) (ns.toList ++ eqs) [] (some only)
        overrides (typeOverrides := tyOverrides)
      writtenImpl := written.foldl (init := writtenImpl) fun acc n =>
        if Modules.isImplName n then acc.insert n else acc
      IO.println s!"{m}: {ns.size} constants"
    IO.FS.writeFile (dir / "modules.txt") ("\n".intercalate (mods.toList.map (·.toString)) ++ "\n")


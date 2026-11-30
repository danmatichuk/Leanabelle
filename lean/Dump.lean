/-
Dumps kernel declarations as S-expressions, for the Isabelle importer (`lean_exec_import.ML`).

  lean --run Dump.lean <output file> <constant name>+

The output holds the named constants and everything they depend on, in dependency order.
Levels and expressions are shared: `(L i ...)` and `(E i ...)` define the level or expression
number `i`, and later lines refer to it by that number. Names are written inline as strings.
-/
import Lean
open Lean

structure St where
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Expr Nat := {}
  visited : NameSet := {}
  /-- If given, only these constants are written; references to others are left open. -/
  only : Option NameSet := none
  /-- Values to write in place of the ones in the environment (`Modules.propProjOverrides`). -/
  overrides : NameMap Expr := {}
  /-- statements to write in place of the ones in the environment -/
  typeOverrides : NameMap Expr := {}
  /-- If given, only the theorems in it are written with their proofs; any other theorem is
      written with its statement and a placeholder for the proof (`Sort 0`), and what only its
      proof refers to is not written. For loading without proofs (`lean_skip_proofs`), where
      such a theorem is taken by its statement. -/
  proofsOf : Option NameSet := none

abbrev M := ReaderT (Environment × IO.FS.Handle) (StateT St IO)

def emit (s : String) : M Unit := do (← read).2.putStrLn s

/-- A string the SMT-LIB reader of Isabelle takes as it is; anything else as its UTF-8 bytes. -/
def encStr (s : String) : String :=
  if s.all (fun c => c.toNat ≥ 32 && c.toNat < 127 && c != '"' && c != '\\') then
    "\"" ++ s ++ "\""
  else
    "(u" ++ s.toUTF8.foldl (fun acc b => acc ++ " " ++ toString b) "" ++ ")"

def nm (n : Name) : String := encStr (n.toString (escape := false))

def lps (ps : List Name) : String := "(" ++ " ".intercalate (ps.map nm) ++ ")"

def nats (ns : List Nat) : String := "(" ++ " ".intercalate (ns.map toString) ++ ")"

partial def dumpLevel (l : Level) : M Nat := do
  if let some i := (← get).levels[l]? then return i
  let s ← match l with
    | .zero => pure "zero"
    | .succ l => pure s!"succ {← dumpLevel l}"
    | .max a b => pure s!"max {← dumpLevel a} {← dumpLevel b}"
    | .imax a b => pure s!"imax {← dumpLevel a} {← dumpLevel b}"
    | .param n => pure s!"param {nm n}"
    | .mvar _ => throw <| IO.userError "level metavariable"
  let i := (← get).levels.size
  modify fun st => { st with levels := st.levels.insert l i }
  emit s!"(L {i} {s})"
  return i

/-- A string literal as the kernel unfolds it: `String.ofList` of the characters, each
    `Char.ofNat` of a number. The Isabelle side has no string literals; a literal is written
    in this form, which is the same term for Lean. -/
def strCtor (s : String) : Expr :=
  let char := mkConst ``Char
  mkApp (mkConst ``String.ofList)
    (s.toList.foldr
      (fun c acc =>
        mkApp3 (mkConst ``List.cons [Level.zero]) char
          (mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.toNat)) acc)
      (mkApp (mkConst ``List.nil [Level.zero]) char))

def expandStr (e : Expr) : Expr :=
  e.replace fun
    | .lit (.strVal s) => some (strCtor s)
    | _ => none

/-- The distinct subterms of the given terms: the size of a declaration with sharing, which is
    what checking it costs (written as `(size name n)` after it, for the loader's batches). -/
partial def sharedSize (es : List Expr) : Nat :=
  (es.foldl (fun s e => go e s) ({} : Std.HashSet Expr)).size
where
  go (e : Expr) (s : Std.HashSet Expr) : Std.HashSet Expr :=
    if s.contains e then s else
    let s := s.insert e
    match e with
    | .app f a => go a (go f s)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t s)
    | .letE _ t v b _ => go b (go v (go t s))
    | .mdata _ b | .proj _ _ b => go b s
    | _ => s

/-- The size of the declaration, and of its statement alone (the first term): for loading it by
    its statement, without its proof. -/
def emitSize (n : Name) (es : List Expr) : M Unit :=
  emit s!"(size {nm n} {sharedSize es} {sharedSize (es.take 1)})"

partial def dumpExpr (e : Expr) : M Nat := do
  if let .mdata _ e := e then return ← dumpExpr e
  if let .lit (.strVal s) := e then return ← dumpExpr (strCtor s)
  if let some i := (← get).exprs[e]? then return i
  let s ← match e with
    | .bvar i => pure s!"bvar {i}"
    | .sort l => pure s!"sort {← dumpLevel l}"
    | .const n ls => pure s!"const {nm n} {nats (← ls.mapM dumpLevel)}"
    | .app f a => pure s!"app {← dumpExpr f} {← dumpExpr a}"
    | .lam _ t b _ => pure s!"lam {← dumpExpr t} {← dumpExpr b}"
    | .forallE _ t b _ => pure s!"pi {← dumpExpr t} {← dumpExpr b}"
    | .letE _ t v b nd => pure s!"let {← dumpExpr t} {← dumpExpr v} {← dumpExpr b} {if nd then 1 else 0}"
    | .lit (.natVal n) => pure s!"natlit {n}"
    | .lit (.strVal s) => pure s!"strlit {encStr s}"
    | .proj s i e => pure s!"proj {nm s} {i} {← dumpExpr e}"
    | _ => throw <| IO.userError "free variable or metavariable in a declaration"
  let i := (← get).exprs.size
  modify fun st => { st with exprs := st.exprs.insert e i }
  emit s!"(E {i} {s})"
  return i

def mark (n : Name) : M Unit := modify fun st => { st with visited := st.visited.insert n }

mutual

partial def deps (e : Expr) : M Unit := (expandStr e).getUsedConstants.forM visit

/-- When only part of the environment is written: the implementation `Impl.n` of `n` (see
    `Impl.lean`) is written before `n`, so that what it depends on precedes `n` as well. -/
partial def visitImpl (n : Name) : M Unit := do
  if (← get).only.isSome && !(`Impl).isPrefixOf n then
    let i := `Impl ++ n
    if (← read).1.contains i then visit i

partial def visit (n : Name) : M Unit := do
  if (← get).visited.contains n then return
  if let some s := (← get).only then
    if !s.contains n then return
  let env := (← read).1
  -- an implementation is written with what it implements: first that constant, which writes
  -- its implementation before itself
  if (← get).only.isSome && (`Impl).isPrefixOf n then
    let orig := n.replacePrefix `Impl .anonymous
    if env.contains orig && !(← get).visited.contains orig then
      visit orig
      if (← get).visited.contains n then return
  let some ci := env.find? n | throw <| IO.userError s!"unknown constant {n}"
  match ci with
  | .ctorInfo v => visit v.induct
  | .recInfo v => visit v.all.head!
  | .inductInfo v => visitInduct v
  | .quotInfo _ => visitQuot
  | .axiomInfo v =>
    let ty := ((← get).typeOverrides.get? n).getD v.type
    mark n; visitImpl n; deps ty
    emit s!"(axiom {nm n} {lps v.levelParams} {← dumpExpr ty})"
    emitSize n [ty]
  | .defnInfo v =>
    let val := ((← get).overrides.get? n).getD v.value
    let ty := ((← get).typeOverrides.get? n).getD v.type
    mark n; visitImpl n; deps ty; deps val
    let hint := match v.hints with
      | .opaque => "opaque"
      | .abbrev => "abbrev"
      | .regular h => toString h.toNat
    emit s!"(def {nm n} {lps v.levelParams} {← dumpExpr ty} {← dumpExpr val} {hint})"
    emitSize n [ty, val]
  | .thmInfo v =>
    let withProof := match (← get).proofsOf with
      | some s => s.contains n
      | none => true
    let ov := (← get).overrides
    let val := if withProof then (ov.get? n).getD v.value else .sort .zero
    let ty := ((← get).typeOverrides.get? n).getD v.type
    mark n; visitImpl n; deps ty; if withProof then deps val
    emit s!"(thm {nm n} {lps v.levelParams} {← dumpExpr ty} {← dumpExpr val})"
    emitSize n [ty, val]
  | .opaqueInfo v =>
    let val := ((← get).overrides.get? n).getD v.value
    let ty := ((← get).typeOverrides.get? n).getD v.type
    mark n; visitImpl n; deps ty; deps val
    emit s!"(opaque {nm n} {lps v.levelParams} {← dumpExpr ty} {← dumpExpr val})"
    emitSize n [ty, val]

partial def visitQuot : M Unit := do
  let env := (← read).1
  let ns := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
  ns.forM mark
  let cis := ns.filterMap env.find?
  cis.forM fun ci => deps ci.type
  for ci in cis do
    emit s!"(quot {nm ci.name} {lps ci.levelParams} {← dumpExpr ci.type})"

partial def visitInduct (v0 : InductiveVal) : M Unit := do
  let env := (← read).1
  let types := v0.all.filterMap fun n =>
    match env.find? n with | some (.inductInfo v) => some v | _ => none
  let ctors := (types.map (·.ctors)).flatten.filterMap fun n =>
    match env.find? n with | some (.ctorInfo v) => some v | _ => none
  let recNames := types.map (·.name ++ `rec) ++
    (List.range v0.numNested).map fun i => v0.all.head! ++ Name.mkSimple s!"rec_{i + 1}"
  let recs := recNames.filterMap fun n =>
    match env.find? n with | some (.recInfo v) => some v | _ => none
  types.forM (mark ·.name); ctors.forM (mark ·.name); recs.forM (mark ·.name)
  types.forM (visitImpl ·.name); ctors.forM (visitImpl ·.name); recs.forM (visitImpl ·.name)
  types.forM (deps ·.type); ctors.forM (deps ·.type)
  recs.forM fun r => do deps r.type; r.rules.forM (deps ·.rhs)
  for v in types do
    emit s!"(ind {nm v.name} {lps v.levelParams} {← dumpExpr v.type} {v.numParams} {v.numIndices} {lps v.ctors} {if v.isRec then 1 else 0})"
    emitSize v.name [v.type]
  for v in ctors do
    emit s!"(ctor {nm v.name} {lps v.levelParams} {← dumpExpr v.type} {nm v.induct} {v.numParams} {v.numFields})"
    emitSize v.name [v.type]
  for v in recs do
    let rules ← v.rules.mapM fun r => do
      pure s!"({nm r.ctor} {r.nfields} {← dumpExpr r.rhs})"
    emit s!"(rec {nm v.name} {lps v.levelParams} {← dumpExpr v.type} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {if v.k then 1 else 0} ({" ".intercalate rules}))"

end

/-- A declaration that is not in the environment, such as an ill-typed one for a test. -/
structure Extra where
  name : Name
  levelParams : List Name := []
  type : Expr
  value : Expr

/-- Writes the named constants, the extra declarations, and everything they depend on. -/
def dumpToSet (env : Environment) (out : System.FilePath) (names : List Name)
    (extras : List Extra := []) (only : Option NameSet := none)
    (overrides : NameMap Expr := {}) (proofsOf : Option NameSet := none)
    (typeOverrides : NameMap Expr := {}) : IO NameSet := do
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn "("
  let act : M Unit := do
    names.forM visit
    for x in extras do
      -- an extra declaration may mention constants that do not exist
      for e in [x.type, x.value] do
        ((expandStr e).getUsedConstants.filter env.contains).forM visit
      emit s!"(thm {nm x.name} {lps x.levelParams} {← dumpExpr x.type} {← dumpExpr x.value})"
      emitSize x.name [x.type, x.value]
  let (_, st) ← (act.run (env, h)).run { only, overrides, proofsOf, typeOverrides }
  h.putStrLn ")"
  return st.visited

def dumpTo (env : Environment) (out : System.FilePath) (names : List Name)
    (extras : List Extra := []) : IO Unit := do
  let _ ← dumpToSet env out names extras

def main (args : List String) : IO UInt32 := do
  match args with
  | out :: names@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `Init }] {} 0
    dumpTo env out (names.map String.toName)
    return 0
  | _ =>
    IO.eprintln "usage: lean --run Dump.lean <output file> <constant name>+"
    return 1

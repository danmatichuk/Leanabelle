# Status and plan

As of 2026-11-28, branch `exec-checker`.

The goal is to port specific Lean 4 results into HOL theorems: export the kernel terms from Lean,
check them with a checker defined in HOL and proved sound, and derive the HOL statement from the
result.

## Current status

### What works

- **Type theory** (`CIC.thy`): Lean 4's kernel rules as an inductive definition in HOL.
- **First checker** (`CIC_Exec*`, `CIC_Incr.thy`): executable, with K-rule and structure eta,
  proved sound relative to the assumption `well_behaved` (subject reduction and unique typing; the
  latter is an open conjecture for Lean). It checks 185 of 185 declarations from the start of
  Lean's `Init`, and rejects all 17 negative tests.
- **Semantic checker** (`CIC_SChk.thy`, `CIC_SChk_Sound.thy`): a second checker proved sound
  directly against a set-theoretic model, with no metatheory assumption. Recursor steps are built
  in for `Nat.rec` and `Eq.rec` only.
- **Model** (`CIC_Model.thy`, `CIC_Struct.thy`, `CIC_Model_Ext.thy`, `CIC_Struct_Ext.thy`,
  `CIC_Port.thy`): `Nat` and `Eq` are interpreted by hand. On top of them, an environment is
  extended one item at a time, and each step keeps the model valid:
  - a definition or theorem, interpreted by the value of its body once it passes the checker
    (`inv_step`);
  - a structure, interpreted by nested dependent pairs of its fields, read off the type of its
    constructor (`inv_struct`). This covers parameters, universe parameters and dependent
    fields. The structure must not live in `Prop` unless it has no fields.
- **Bridge to HOL** (`CIC_Bridge.thy`, `lean_port.ML`), one line per declaration:
  - `Lean_Port.define`: a Lean definition becomes a HOL constant defined by the translated body;
  - `Lean_Port.constant`: any Lean constant whose type has a HOL counterpart becomes a HOL
    constant, without an equation (its properties come from ported theorems);
  - `Lean_Port.theorem`: a Lean theorem becomes a HOL theorem.
  Covered in statements: `Nat`, functions between covered types, `Nat.zero`, `Nat.succ`,
  `Nat.rec` with a constant motive, `Eq`, universal quantification and implication.
- **Ported results**
  - `Port_Thm.thy` (from `lean/Port.lean`): `myadd`, `mydouble`, and `myadd_comm`,
    `myadd_assoc`, `mydouble_congr`.
  - `Test_AddComm.thy` (from `lean/Cone.lean`): Lean's own `Nat.add_comm` with its 35
    dependencies, including the structures `HAdd`, `Add`, `OfNat`, `PProd` and `PUnit`. The
    result is the HOL theorem `lean_add_comm: n + m = m + n`. The check of the 35 items takes
    about 2.4 s.
- **Batch build**: `isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC` passes (about 45 s).

### What the ported theorems rest on

- `ZFC_in_HOL`;
- two axioms in `CIC_Sets.thy`: the universes are closed under dependent function spaces
  (`U_Pi` and the three with it) and under dependent pairs (`U_Sigma`);
- the code generator (`eval`).

### What does not work yet

- Inductive types other than `Nat`, `Eq` and structures: `Prod` and friends are structures and
  work, but `List`, `Option`, `Or`, `Exists`, `False`, `Decidable` and so on are not modelled.
  Structures in `Prop` with fields (`And`, `Iff`) are not modelled either.
- Recursors of structures (`PProd.rec` and so on) are dropped from the environment; a
  declaration that uses one is rejected.
- Statements have to be put in terms of constants whose types have HOL counterparts. A statement
  that mentions type classes directly (`n + m` rather than `nadd n m`) cannot be bridged; the
  wrapper is written on the Lean side, as in `lean/Cone.lean`.
- The bridge handles only constants without universe parameters.
- `Test_Port.thy` and `Test_AddComm.thy` read their export without Isabelle tracking the file:
  after a new export, the theory has to be edited to be re-run.
- Strings and quotients are not modelled. The semantic checker has no cache.

## Plan

1. **A larger target from Lean's `Nat` library**
   - Pick a few theorems about `Nat` multiplication, order (`Nat.le` is an inductive family in
     `Prop`) and subtraction, export their cones, and see what fails.
   - This decides the order of the next two steps.

2. **Propositions**
   - `And`, `Iff` (structures in `Prop`), `Or`, `Exists`, `False`, `True`, `Not`: values in
     `Props`, recursor steps, and bridge rules to the HOL connectives.
   - `Nat.le`: either modelled directly or avoided by wrapping statements with a
     characterisation.

3. **Further data types, on demand**
   - `List`, `Option`, `Bool`, `Decidable`: each needs a value, recursor equations and a built-in
     recursor step. After two or three by hand, decide whether a generic schema for inductive
     types is worth formalising.

4. **Bridge**
   - Type classes in statements: describe an instance applied to `Nat` by the HOL operation, so
     that wrappers on the Lean side are no longer needed.
   - Universe-polymorphic and type-polymorphic constants.

5. **Performance, when needed**
   - Add the cache to the semantic checker through the code generator, leaving the HOL definitions
     as they are.
   - The bridge spends 3 to 7 s per declaration on the `Nat.add_comm` environment, almost all of
     it in evaluating the lookup; share that work between declarations.

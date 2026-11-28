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
  - `Test_NatLib.thy` (from `lean/NatLib.lean`): `Nat.add_assoc`, `Nat.mul_comm`,
    `Nat.left_distrib` and `Nat.sub_self` as statements about HOL's `+`, `*` and `-`, from a
    cone of 97 items (checked in 0.8 s once compiled; about 9 s with compilation).
  - `Test_NatLib2.thy` (from `lean/NatLib2.lean`): `Nat.mul_assoc` and `Nat.add_sub_cancel`,
    whose proofs use `True`, `Iff` and the axiom `propext`.
  - `Test_NatLib3.thy` (from `lean/NatLib3.lean`): `Nat.succ_ne_zero`, as
    `Suc n = 0 ==> False`. Its proof uses `False.rec` and `Bool.rec`.
- **Inductive types by implementation** (`lean/Impl.lean`): a non-recursive inductive type is
  not modelled as such. Its constants are implemented by ordinary definitions on the Lean side,
  in the namespace `Impl`, and each implementation is checked here against the type that Lean
  gives to the constant. Nothing about them is trusted: a wrong implementation fails the check.
  - Propositions by their impredicative encodings: `True`, `False`, `Iff` (for example
    `Impl.True := ∀ p : Prop, p → p`).
  - Large elimination (`False.rec`) by a cast along an equation between types.
  - `Bool` as the numbers below two, with `Bool.rec` by `Nat.rec`.
  - The items of an export are sorted by dependency (`sort_items`), since implementations use
    constants that the export lists later.
- **Structure eta** in the semantic checker (`s_struct_eta`), proved sound: two terms of a
  structure type are equal if their projections are, when one is a constructor application or
  the structure has no fields. `Bool.rec` above needs it.
- **Axioms** (`inv_ax` in `CIC_Struct_Ext.thy`, `CIC_Axioms.thy`): an axiom is added in a step of
  its own, with a HOL proof that its statement holds in the model. Done for `propext`.
- **Survey** (`lean/Survey.lean`): what a few more `Nat` theorems depend on. `Nat.mul_assoc`,
  `Nat.add_sub_cancel` and `Nat.succ_ne_zero` need `True`, `Iff`, `False`, `Bool` and the axiom
  `propext`; `Nat.le_refl` and `Nat.le_trans` need the inductive family `Nat.le` (and `HEq`).
- **Batch build**: `isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC` passes (about 45 s).

### What the ported theorems rest on

- `ZFC_in_HOL`;
- two axioms in `CIC_Sets.thy`: the universes are closed under dependent function spaces
  (`U_Pi` and the three with it) and under dependent pairs (`U_Sigma`);
- the code generator (`eval`).

### What does not work yet

- Inductive types other than `Nat`, `Eq`, structures, and those implemented in `lean/Impl.lean`:
  `List`, `Option`, `Or`, `Exists`, `And`, `Decidable`, `Nat.le` and so on.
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

1. **More inductive types by implementation**
   - `Or`, `Exists`, `And` (type, constructors, recursors); `Decidable`, `Option`, `Sum` and
     similar as subtypes or pairs over `Bool`, in the way `Bool` sits over `Nat`.
   - Recursors of structures (`PProd.rec` and so on) by projections, now that the checker has
     structure eta. Projections of structures in `Prop` (`And.left`, `Iff.mp`) need separate
     care: the checker and the model know projections only for modelled structures.
   - Recursive types (`List`) cannot be implemented this way without an encoding over `Nat`.
   - `Nat.le`: modelled by hand as the one recursive family, or avoided by wrapping statements
     with a characterisation.

2. **Further data types, on demand**
   - `List`, `Option`, `Bool`, `Decidable`: each needs a value, recursor equations and a built-in
     recursor step. After two or three by hand, decide whether a generic schema for inductive
     types is worth formalising.

3. **Bridge**
   - Type classes in statements: describe an instance applied to `Nat` by the HOL operation, so
     that wrappers on the Lean side are no longer needed.
   - Universe-polymorphic and type-polymorphic constants.

4. **Performance, when needed**
   - Add the cache to the semantic checker through the code generator, leaving the HOL definitions
     as they are.
   - `Lean_Port.port` consults the environment once for a list of declarations; what remains
     is about 1 s per declaration on the 97-item environment.

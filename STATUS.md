# Status and plan

As of 2026-11-28, branch `exec-checker`, commit `b66c2f0`.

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
- **Model** (`CIC_Model.thy`, `CIC_Model_Defs.thy`, `CIC_Port.thy`): `Nat` and `Eq` interpreted by
  hand; definitions and theorems are added one at a time, each interpreted by the value of its
  body once it passes the checker.
- **Bridge to HOL** (`CIC_Bridge.thy`, `lean_port.ML`): `Lean_Port.define` turns a checked Lean
  definition into a HOL constant, and `Lean_Port.theorem` turns a checked Lean theorem into a HOL
  theorem, one line each. Covered: `Nat`, functions between covered types, `Nat.rec` with a
  constant motive, `Eq`, universal quantification and implication.
- **Ported results** (`Port_Thm.thy`, from `lean/Port.lean`): the definitions `myadd` and
  `mydouble`, and the theorems `myadd_comm`, `myadd_assoc` and `mydouble_congr`, over HOL's
  `nat`. They rest on `ZFC_in_HOL`, the universe axioms in `CIC_Sets.thy`, and `eval`.
- **Batch build**: `isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC` passes (about 45 s).

### What does not work yet

- Only `Nat` and `Eq` are modelled. Structures, type classes, `List`, strings and quotients are
  not, so nothing from Lean's actual library can be ported yet.
- The bridge handles only constants without universe parameters, and no type arguments.
- `Test_Port.thy` reads `export/port.sexp` without Isabelle tracking the file: after a new
  export, the theory has to be edited to be re-run.
- The semantic checker has no cache. It is fast on the port target but took 0.75 s on the
  185-declaration export before the recursor rules became built-in.

## Plan

Steps 1 (housekeeping) and 2 (automating the bridge to HOL) of the first plan are done.

3. **Structures in the model**
   - Interpret a structure as an iterated dependent pair, with `m_proj` as the projections.
   - Discharge the two `smodel` conditions that are currently vacuous (`proj_ty_ok`,
     `proj_red_ok`), and add the constructor and structure-eta steps to the checker.
   - This unlocks type classes (`Add`, `HAdd`, `OfNat`), which stand between the current state and
     the real `Nat.add_comm`.

4. **Target: the real `Nat.add_comm`**
   - Export its dependency cone from Lean and see what else it pulls in. Expected: `Nat.add` by
     structural recursion (`Nat.below`, `PProd`), `Nat` literals, and possibly `Decidable`.
   - Model each additional inductive type by hand as it comes up.

5. **More inductive types, on demand**
   - `Prod`, `And`, `Or`, `Exists`, `False`, `True`, `List`: each needs a value, a recursor
     equation and a built-in recursor step.
   - After three or four by hand, decide whether a generic schema for inductive types is worth
     formalising. For porting specific results, hand-written instances may stay cheaper.

6. **Performance, when needed**
   - Add the cache to the semantic checker through the code generator, leaving the HOL definitions
     as they are.
   - Look at the roughly 20 s compile step per environment in the first checker only if it gets in
     the way.

Step 3 is the largest piece of proof work. Quotients and strings are left out
until a target needs them.

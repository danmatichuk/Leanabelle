# Status and plan

As of 2026-11-29, branch `exec-checker`.

The goal is to port specific Lean 4 results into HOL theorems: export the kernel terms from Lean,
check them with a checker defined in HOL and proved sound, and derive the HOL statement from the
result.

## Current status

### What works

- **Type theory** (`CIC.thy`): Lean 4's kernel rules as an inductive definition in HOL.
- **Semantic checker** (`CIC_SChk.thy`, `CIC_SChk_Sound.thy`): the checker, proved sound directly
  against a set-theoretic model, with no metatheory assumption; run as generated code on
  environments read from Lean (`CIC_SRun.thy`, `CIC_Import.thy`). The first checker, proved sound
  relative to an assumption on the metatheory (`CIC_Exec*`, `CIC_Run`, `CIC_Incr`, with the
  declarative checker `CIC_Check`), has been retired; its tests of positive and negative cases
  (`Test_Cases`) now run on this one.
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
  `Nat.rec` with a constant motive, `Eq`, universal quantification and implication, constants
  with values in `Prop` (they become HOL predicates); and, with
  rules that the setup registers for each environment (`CIC_Axioms.thy`):
  `False`, `True`, `And`, `Or`, `Iff`, `Exists`.
- **Setup in one step** (`lean_setup.ML`): `Lean_Setup.setup` takes an export and does the
  import, the dependency sort, the check, the `propext` step where the axiom occurs, and the
  registration of the connective rules. It provides the theorem `<name>_inv`, after which
  `Lean_Port.port` carries declarations over. Porting a new result is then a Lean file with the
  statements, one `setup` line and one `port` list (see `Test_Setup.thy`). The setup takes
  15 to 20 s per export: it generates code for the environment twice, once to read off what it
  needs and once to prove everything that is proved by evaluation.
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
  - `Test_Setup.thy` (from `lean/NatLib4.lean`): `Nat.succ.inj`, `Nat.add_left_cancel`,
    `Nat.mul_eq_zero` (one direction), `Nat.exists_eq_succ_of_ne_zero`, `Nat.add_eq_zero_iff`
    (one direction), with `∨`, `∧` and `∃` in the statements. The cone has 147 items; they
    check in about 1 s once compiled.
  - `Test_Setup.thy` (from `lean/NatLib5.lean`, exported with `#port_dump`): `Nat.lt_irrefl`,
    `Nat.lt_trans`, `Nat.le_of_lt`, `Nat.lt_or_ge`, `Nat.add_le_add`, `Nat.le_antisymm_iff` as
    statements about HOL's `<`, `≤` and `+`; the cone also has `forall_congr`, which uses
    `funext`.
  - `Test_Setup.thy` (from `lean/NatLe.lean`): `Nat.le_trans`, `Nat.le_antisymm` and
    `Nat.le_total` as statements about HOL's `≤`. The cone has 169 items.
- **Inductive types by implementation** (`lean/Impl.lean`): a non-recursive inductive type is
  not modelled as such. Its constants are implemented by ordinary definitions on the Lean side,
  in the namespace `Impl`, and each implementation is checked here against the type that Lean
  gives to the constant. Nothing about them is trusted: a wrong implementation fails the check.
  - Propositions by their impredicative encodings: `True`, `False`, `Iff`, `And`, `Or`,
    `Exists`, `HEq`, with constructors and recursors (for example
    `Impl.True := ∀ p : Prop, p → p`).
  - Large elimination (`False.rec`, `And.rec`, `HEq.rec`) by proof irrelevance, or by a cast
    along an equation between types.
  - Inductive predicates that eliminate into `Prop` only, recursive and indexed ones included,
    by the same kind of encoding (the least relation closed under the constructors): `Nat.le`
    and the auxiliary `Nat.le.below` that Lean derives from it. These two are written by hand;
    for any other such predicate (no mutual or nested recursion) `lean/ImplGen.lean` generates
    the type, the constructors and `rec`. `Test_IndPred.thy` ports a statement whose proof goes
    through a predicate defined for it (`2 * n = Suc (2 * k) ⟹ False`, by way of an inductive
    "even"); `lean/ImplGenTest.lean` runs the generator on further shapes (parameters, `below`,
    recursive arguments under binders, universe parameters).
  - `Bool` as the numbers below two, with `Bool.rec` by `Nat.rec`.
  - Recursors of structures (`PUnit.rec`, `PProd.rec`, `PSigma.rec`, `Decidable.rec`) by
    projections. (`Decidable` is a structure in this version of Lean.)
  - Projections of structures in `Prop`: the projection functions (`And.left`, `Iff.mp`) and
    `casesOn` are implemented too, overriding Lean's bodies, which use primitive projections.
    A primitive projection on such a structure elsewhere in a term is still rejected.
  - The items of an export are sorted by dependency (`sort_items`), since implementations use
    constants that the export lists later.
- **Structure eta** in the semantic checker (`s_struct_eta`), proved sound: two terms of a
  structure type are equal if their projections are, when one is a constructor application or
  the structure has no fields. `Bool.rec` above needs it.
- **Axioms** (`inv_ax` in `CIC_Struct_Ext.thy`, `CIC_Axioms.thy`): an axiom is added in a step of
  its own, with a HOL proof that its statement holds in the model. Done for `propext`, and for
  `funext`: Lean proves it from quotients, which the model does not have, but functions in the
  model are extensional, so the statement holds and replaces Lean's proof.
- **Statements without type classes** (`lean/Ops.lean`, `wrapType` in `lean/ImplGen.lean`,
  `port_operations` in `lean_setup.ML`): a statement such as `n + m = m + n` is an application of
  `HAdd.hAdd` to instances, which has no direct counterpart in HOL.
  - `#port_dump` restates every listed theorem over plain constants (`Port.nadd`, `nmul`, `nsub`,
    `nle`, `nlt`; numerals as `Nat.succ`/`Nat.zero`; `¬` and `≠` as implications to `False`) as a
    theorem `Port.<name>` proved by the original. Lean's kernel checks that the two statements
    agree, and so does the checker here.
  - The export also carries the theorems that determine each constant (for example
    `nadd n 0 = n` and `nadd n (succ m) = succ (nadd n m)`). The setup ports them and derives
    that the constant is HOL's operation (`<B>_ops`, for example `N6_nadd = (+)`).
  - `Lean_Port.port` takes the restated version of a theorem when there is one and rewrites with
    those equations. So `(Theorem, "Nat.add_comm", b)` gives `n + m = m + n` with nothing written
    by hand on either side. `Test_Ops.thy` does this for 14 theorems (`lean/NatLib6.lean` only
    lists their names).
- **Survey** (`lean/Survey.lean`): what a few more `Nat` theorems depend on. `Nat.mul_assoc`,
  `Nat.add_sub_cancel` and `Nat.succ_ne_zero` need `True`, `Iff`, `False`, `Bool` and the axiom
  `propext`; `Nat.le_refl` and `Nat.le_trans` need the inductive family `Nat.le` (and `HEq`).
- **Names** (`Base/CIC.thy`, `Base/Code_Name_Literal.thy`): `name` is a type of its own, a
  typedef over strings of 7-bit characters, written `Name STR ''Nat''`. `CIC.thy` holds only the
  logic. `Code_Name_Literal.thy` holds all code generation for it: a name is represented by a
  string of the target language (`[code abstype]` over `String.literal`), instead of a list of
  characters spelled out one by one. It is imported where evaluation happens (`CIC_Level`,
  `CIC_Run`). The importer escapes other bytes of a Lean name. This cut the test session from
  3:25 to 2:06.
- **Sharing in imported environments** (`share` in `Base/lean_exec_import.ML`): an export is a
  graph, but as HOL terms every expression was repeated at each occurrence (about 6.5 times the
  size). Now an expression that occurs more than once and has at least `lean_share_min`
  constructors (default 8; `declare [[lean_share_min = n]]`, 0 for none) gets a constant of its
  own. On `natlib6`, import + setup + one `port` call: 44 s without sharing, 30 s at 2 or 8,
  38 s at 32 (one run each). The test session went from 2:06 to 1:19.
- **Where evaluation time goes** (measured on `natlib6`): compiling the checker itself takes
  0.1 s, so precompiling it would gain nothing. The code generator translates the
  environment's constants into its intermediate program, about 6.5 s, and keeps the result only
  for the exact theory it was made in; a second evaluation in the same theory takes 0.8 s. So
  every command that evaluates after the theory has changed pays the translation again.
  `Lean_Setup.setup_port b path specs` therefore does setup and porting in one step, with all
  evaluation before anything is added to the theory; a separate `Lean_Port.port` later costs
  one more translation. (`code_reflect` is not usable here: it refuses types with an abstract
  code representation, and `nat`, `name` and `tm` have one.)
- **Lean modules as a chain of environments** (`lean/Modules.lean`, `Port/CIC_Entries.thy`,
  `Port/CIC_Wire.thy`, `Port/lean_module.ML`, session `Lean_Init` in `Modules/`). Lean modules
  are loaded like theories, each processed once, with no proof term kept.
  - Lean side: `#port_modules` writes one file per module of a chain (the modules that
    `Modules.roots` import, then `Modules.last`), each with only its own declarations and their
    implementations. The files go to `export/mod/`, which is not checked in (8.5 MB for 58
    modules; `LEAN_PATH=. lean -o Modules.olean Modules.lean` rewrites them). Implementations
    are generated for every structure in `Prop`, every inductive predicate, and the recursor of
    every other structure.
  - Logic (`CIC_Entries.thy`): a theorem is added by its statement alone. `inv_thm`: if the
    model is valid and a proof term checks against a statement that is a proposition, the model
    extended by the statement is valid; the proof term is not in the conclusion. `inv_entries`
    is the same for a list of entries (definitions and structures with bodies, theorems as
    statements), given the list of proofs.
  - Loader (`Lean_Module.load`): sorts a module's declarations by dependency and takes them in
    batches. One evaluation finds which check; those are defined in a form that can be compiled
    once (`code_reflect`, then the code equations are dropped, so later evaluations generate no
    code for them); a second evaluation proves that they check, and `inv_entries` extends the
    chain. Proof terms occur only in the terms of these two evaluations. A later proof refers
    to a theorem by name and finds its statement in the environment. A batch that fails or
    takes too long is split. `propext` and `funext` are links of their own, with the proofs
    that they hold in the model.
  - Porting from the chain: `Lean_Setup.chain` registers the connectives and the operations of
    `Nat` for the chain's environment; `Lean_Port.port` with the chain's theorem then works as
    before. Targets are restated in a Lean module of their own (`lean/Targets.lean`,
    `#restate`), the last of the chain, so that adding one changes only that module.
  - Result (`Modules/Lean_Targets.thy`): the 14 theorems of `Test_Ops`, ported from the chain.
    The session takes 6:45 when it searches (17.5 minutes before the batches ran in parallel):

    | Module | Kept | Left out | Time |
    |---|---|---|---|
    | `Init.Prelude` | 1,431 | 678 | 154 s |
    | `Init.Coe` | 143 | 3 | 4 s |
    | `Init.SizeOf` | 79 | 92 | 6 s |
    | `Init.Core` | 758 | 333 | 76 s |
    | `Init.SimpLemmas` | 187 | 16 | 12 s |
    | `Init.Data.Zero`, `Init.Data.NeZero` | 35 | 0 | 13 s |
    | `Init.Data.Nat.Basic` | 468 | 6 | 59 s |
    | `Init.ByCases` | 8 | 3 | 4 s |
    | `Init.PropLemmas` | 374 | 71 | 43 s |
    | `Init.Data.Nat.MinMax` | 43 | 0 | 10 s |
    | `Ops`, `Targets` | 49 | 4 | 8 s |

    Left out in `Init.Prelude`: Lean's syntax and macro types (228), `List`, `Array`, `String`,
    the recursors of inductive types that are not structures, and declarations that hit the
    time limit (`UInt32`, `Char`, `BitVec` with large numerals).
  - `Tests/Test_Module.thy` runs the loader on a slice of `Init.Prelude` (250 constants,
    `lean/ModuleSample.lean`; 51 s, of which about 30 s is one declaration timing out).
  - Parallel phases: a run of batches is compiled first (all candidates, in order), then the
    batches are searched in parallel, each against the environment of everything before it;
    what refers to something rejected is dropped, and the batches are certified in parallel.
  - Plans (`Lean_Module.load_plan`, `plans/<module>.plan`): the list of declarations a search
    kept. With a plan the search is skipped and only the listed declarations are compiled and
    certified; a plan that does not check is an error. Deleting a plan searches again. A plan
    also fixes what timed out at the time of the search (in `Init.PropLemmas` four declarations
    fewer were kept than in the sequential run, at the 2 s floor).
  - Any change to the `Port` session rebuilds `Lean_Init`; the slice is for working on the
    loader (42 s searching, 7 s with its plan).
  - Wider chain (`Modules/Lean_Div.thy`): `Init.Data.Nat.Div.Basic` (42 kept of 116) and
    `Init.Data.Nat.Dvd` (46 of 61); `Init.WF` is not loaded, and most `/` and `%` lemmas are
    left out (size limit, time limit, or they depend on those). `Lean_Targets` now ports 24
    theorems, with powers, `min`/`max` and divisibility. `Nat.pow_le_pow_left` needs more than
    the 2 s the search gave it; it is in by the plan. The session takes 3:30 with the plans.
  - Options of the loader, all set in the loading theory: `lean_batch_size`,
    `lean_batch_seconds`, `lean_min_seconds`, `lean_skip_proofs`, `lean_module_log`.
  - Without proofs (`lean_skip_proofs`): only declarations with public names and what their
    statements and bodies refer to; definitions and structures are checked, statements are
    checked to be propositions, and that the theorems have proofs is taken from the oracle
    `lean_skip_proofs` (`inv_entries_ex`), which shows in `thm_oracles` of what is ported. A
    full-mode plan is used if there is one; otherwise the plan is `<plan>.skip`. The whole
    chain this way: 1:17 against 3:30, 3,006 declarations against 3,669; the lemma modules
    take 1 to 3 s each, `Init.Prelude` 25 s and `Init.Core` 17 s (mostly definitions).
    `Tests/Test_Module_Skip.thy` runs the slice this way. Proof terms are still parsed.
    For a whole build it is the system option of the same name (`etc/options`):
    `isabelle build -o lean_skip_proofs ...`. The repository has to be registered as a
    component for that (`isabelle components -u <dir>`), also to build `CIC_Port` at all.
    Isabelle does not rebuild a session because an option on the command line changed: add
    `-c` to switch the mode of a session that is already built.
  - Survey (`Survey/Lean_Survey.thy`, session `Lean_Survey`; `Survey/classify.py`,
    `Survey/result.txt`): all 55 library modules without proofs, and for what is left out the
    declarations that are the cause. 4,814 of 8,030 accessible declarations are kept; `List`
    blocks 3,001 (2,829 alone), time limits 226, quotients 49, `Acc` 71. No definition or
    statement is rejected by the checker on its own.
  - Types with several constructors or none, without indices or recursion (`Option`, `Sum`,
    `Int`, `Except`, enumerations): `ImplGen.implSumType` generates implementations as pairs
    of the constructor's number and its fields (`ImplAux.DPair`), with `rec` by `Nat.rec` on
    the number. Nothing changed in the model. `Tests/Test_Sum.thy` checks a slice with proofs.
    Not `PEmpty` (its sort can be `Prop`). With them the chain keeps 1,515 in `Init.Prelude`
    (was 1,431) and 968 in `Init.Core` (was 758). `noConfusion` of types with four or more
    constructors runs into the 2 s limit.
  - Operations on natural numbers on literals (`s_natop`, `CIC_SChk.thy`): the environment
    records constants that are `+`, `-`, `*`, `^`; normalisation computes them on two
    literals, as Lean's kernel does. A model has to agree (`natops_ok` in `inv`, `inv_natop`).
    That a constant is the operation is derived in the chain from ten equations of
    `lean/Impl.lean` (`ImplAux.NatOp`, by `rfl`), which the loader takes first in their module
    and ports (`natop_emb`); each operation is a link of its own. Without this, `256 = 2 ^ 8`
    does not finish (`UInt8.ofNatLT`, `Char.ofNatAux`). Not `div`, `mod`, `ble`, `beq`.
  - Rules by equations (`s_rule`): for a constant like a recursor, the name of a theorem
    `R xs (c ys) = rhs` per constructor. The checker rewrites with it after checking the
    arguments against the binders of the theorem's statement and comparing the instance of
    the left side with the term; so recording a rule needs no proof (`inv_rule`), and `inv`
    has no clause for it (soundness uses that an inhabited equation holds, `eq_ok`). A
    constant with an entry is not unfolded (`s_unf`), nor are the constructors of its rules:
    a recursor at a variable is stuck and a constructor application stays one, as in Lean.
    `ImplGen.implIotaEqs` generates the theorems (`ImplAux.Iota.<constructor>`, by `rfl`); the
    loader records a rule after all the equations of its recursor (`ERule`).
  - Types that are recursive in one argument (`List`, `Lean.Name`): `ImplGen.implLinearRec`
    implements them as pairs of a depth and a value of a type defined by `Nat.rec` on the
    depth (a list is its length with the tuple of its elements). Without the rules,
    functions by dependent matches (`List.get`, `List.hasDecEq`) do not finish; with them
    the slice of `Tests/Test_List.thy` checks completely, with proofs (176 declarations).
  - String literals are written by the exporter as `String.ofList` of `Char.ofNat` numerals,
    the form Lean's kernel unfolds them to; the checker has none.
  - `lean_max_size` (300,000): a declaration larger than a batch is a batch of its own, up
    to this size. `lean/Export.lean` now runs the export; `lean/Modules.lean` only defines it.
  - The chain now (full mode, by its plans, 4:28): `Init.Prelude` 1,685 kept, `Init.Core`
    1,008, `Init.Data.Nat.Div.Basic` 75 of 116; 24 targets. `Nat.pow_le_pow_left` is added
    to its plan by hand after a search (it takes about a minute).
  - Survey with all of this: 6,217 of 8,096 accessible declarations kept. Left out: tree
    shaped and nested types (`Lean.ParserDescr`, `Lean.Syntax`, `Std.Format`: 1,471), `Acc`
    (71), quotients (49), time limits (99).
  - `Acc` (`Model/CIC_Acc.thy`, `Port/CIC_Acc_Port.thy`): in the model by itself, as `Nat`
    and `Eq` are. `Acc r x` is true if `x` is in the accessible part; `Acc.rec` is defined by
    well-founded recursion over it (`accF`), lies in its type (`accrecV_mem`) and computes at
    `Acc.intro` (`accrec_iota`). The three declarations and the equation for the recursor are
    read from `export/acc.sexp` (`lean/AccDump.lean`); their interpretations are those types
    (`interp_acc*_ty`), the equation holds (`acciota_holds`), and a valid model is extended
    by them (`inv_acc`, with `inv_val`: a constant with a value that lies in its type). The
    loader adds them as one link and records the equation as a rule; its proof (`rfl` in
    Lean) is not checked, it holds in the model. `WellFounded` and other propositions with
    one constructor that are not structures get implementations from
    `ImplGen.implPropSingle`. Loaded on top of the chain, `Init.WF` keeps 121 of 124 with
    proofs (`WellFounded.fix`, `WellFounded.fix_eq`, `Nat.strongRecOn`, the lexicographic
    orders); it is not in the chain's theories yet.
  - `PEmpty` (`Model/CIC_PEmpty.thy`, `Port/CIC_PEmpty_Port.thy`): no definition can stand in
    for it, since it must be empty in every `Sort u`, `Prop` included. In the model it is the
    empty set in every sort, and `PEmpty.rec` a function on the empty set (`inv_pempty`); the
    two declarations are read from `export/pempty.sexp` (`lean/PEmptyDump.lean`) and the
    loader adds them as one link (`commit_model_link`, shared with `Acc`). `casesOn`, `recOn`,
    `noConfusion`, `PEmpty.elim` and two instances in `Init.Core` then check as definitions.
  - Survey after string literals: 6,381 of 8,096 kept. Timeouts that remain at a 10 s floor:
    `_sparseCasesOn` helpers and `noConfusion` of the `DoResult` types (146 blocked).
  - Environments in generated code (`Port/Code_Senv_Wire.thy`; the logic is unchanged). A
    profile showed that looking up a constant took most of the time: the tables of `senv` are
    functions, one closure per declaration. Now an environment is a base of search trees
    over the compiled entry types (`wenv`, converted at lookup) with an overlay for what an
    evaluation adds (`Senv`, a constructor for code). Every link defines its base from the
    one before, compiles it once, and has the theorem that its environment is the one of the
    base (`wenv_exts`) as the environment's code equation; so an evaluation does not build
    the chain's environments again. `DoResultPRBC.noConfusion` alone: 63 s to 5 s; `Targets`
    at the end of the chain: 10 s to 1.6 s.
  - The chain (`Modules/Lean_Data.thy` added: monads, `Option`, `Int`, `List.Basic`,
    `Init.WF`, `Fin`, fixed-width integers, `Char`, `GetElem`): 34 modules, about 6,100
    declarations with proofs, 5:34 in full mode by the plans, 24 targets. What then still ran
    into the 2 s limit was mostly comparisons of large numerals in proofs (since computed on
    literals, below).
  - Without proofs and with a plan of the full mode, the loader keeps everything the plan
    lists, so that a module can be loaded with proofs on top of a base without them: the
    way to try something on a late module (`declare [[lean_skip_proofs = false]]` there and
    `-o lean_skip_proofs`).
  - Comparisons on literals: `Nat.ble` and `Nat.beq` have a result in `Bool`, so they go
    through functions into the numbers (`ImplAux.NatOp.ble`, `beq`: one for true), which are
    operations like the others; on literals, `Nat.ble`/`Nat.beq` are rewritten with a checked
    equation in terms of them (`natfn = FOp | FEqn`, `s_nateqn_red`). The literal of a number
    is a request of its own (`RNat`: a literal, `Nat.zero`, or `Nat.succ` of one), so that
    `succ` of a computed literal counts as a literal. `UInt.BasicAux` 73 to 84 of 84.
  - `div` and `mod` on literals: determined together by `m * (n / m) + n % m = n`,
    `n / 0 = 0` and the remainder below the divisor (`nat_divmod_char`), from the library's
    lemmas; those are in `Init.Data.Nat.Div.Basic`, later than the operations, so the loader
    takes an operation's equations from the module they come in, with what it needs ported
    again from the chain. Operations in general: constants first, then the equations.
  - Projections out of propositions: proofs use `h.1` on `And`, `Iff`, `Equivalence` and the
    like, which are not structures for the checker (they are implemented, as
    `∀ p, (a → b → p) → p` and so on). The export now writes such a projection as an
    application of the projection function, with the parameters from the type of the
    projected term (`Modules.unfoldPropProjs`, in Lean's elaborator). This was what blocked
    `Nat.div_add_mod` and about 60 declarations behind it: `Div.Basic` 97 to 119 of 119,
    `Bitwise` 23 to 43 of 45, `Fin.Basic` 78 to 90 of 90, `Dvd` 47 to 61 of 61.
  - The chain follows Lean's order of modules: division after `Init.WF` (it is defined by
    well-founded recursion), divisibility last.
  - `Classical.choice`: data, not a proposition, so it has a value in the model, the choice
    of HOL on the type; `Nonempty α` (implemented as `∀ P, (α → P) → P`) has an element only
    if `α` does (`inv_choice`). With it `Classical.ofNonempty` and two `Nonempty` instances.
  - Quotients (`Model/CIC_Quot.thy`, `Port/CIC_Quot_Port.thy`): `Quot r` is the set of
    representatives of the classes of the equivalence closure of `r` (in `Prop`, the
    proposition itself); `Quot.lift` computes at `Quot.mk` (a rule, `ImplAux.Iota.Quot.mk`),
    `Quot.ind` and the axiom `Quot.sound` hold (`inv_quot`). Added as one link in
    `Init.Prelude`.
  - Why a declaration is rejected: `Lean_Module.diagnose` finds a smallest subterm without a
    type, with the types of the binders around it (`diag` in `Port/CIC_Module.thy`; nothing
    is proved about it).
  - A second checkout (for work in parallel): only `isabelle-component/` is registered as a
    component, so the sessions of a checkout are seen only where a build passes it with
    `-d`; with `CIC_HEAPS=<dir>`, a build writes its heaps there and reads the usual ones
    (`isabelle-component/etc/settings`).
  - Search and certification can disagree: a batch is searched against all candidates before
    it, and certified against what was kept. When a kept candidate does not check where it is
    certified, it is left out and the module's batches are committed again (seen once:
    `Quotient.lift₂`, `Quotient.liftOn₂`, `Quotient.rel`; the cause is not known yet).
  - The chain now: 34 modules, 6,312 declarations with proofs, 5:37 in full mode by the plans
    (29 November 2026). `Init.Prelude` 1,925 kept (297 left out, nearly all syntax machinery:
    `Lean.Syntax`, `ParserDescr`, `Macro`), `Init.Core` 1,086 (70), `List.Basic` 712 (36),
    `GetElem` 53 (69), `Char.Basic` 26 (4: `toLower`, `toUpper` time out).
  - Normalisation of an application (`s_whnf`): the function is normalised without unfolding
    definitions, as in Lean's kernel; if that changed it, the application is normalised again,
    so that an operation on literals or a rule is tried on what the head has become (an
    instance projection that turns into `Nat.mod`) before that constant is unfolded; the head
    is unfolded one step only when nothing else applies. `HMod` on two literals went from more
    than 20 s to 0.4 s. `Char.toLower` and its proof now check; `Char.toUpper._proof_1` still
    takes about 12 s, spent on character literals (`Char.ofNat n`, whose projections check
    the arguments of `Char.mk` each time, as the semantic checker caches nothing). The chain:
    6,314 declarations, nothing lost, 6:02 in full mode.
  - Answers of the semantic checker are cached in the generated code (`CIC_SRun.thy`): each
    call of `schk` from outside makes a fresh hash table that grows, and its recursive calls
    share it; logically `schk_m T C = schk C`, and the code equations follow from the
    recursive equation of `schk`. The chain: 6,314 declarations in 5:14 (`Lean_Init`).
    `Char.toUpper._proof_1`, more than 14 s before, now checks: `Char.Basic` keeps all 30,
    searched in 2.7 s.
  - Checking a few declarations on their own (`lean/ConeExport.lean`): `#port_cone "base"
    "target" c...` writes two module files. The base has what the `c` depend on, from all
    modules of the chain (implementations, projections rewritten, the equations of the
    operations on numbers, the rules of the types that are reached), every theorem by its
    statement only and without what only proofs refer to (`proofsOf` in `Dump.lean`); the
    target has the `c` with their proofs. The base is loaded on top of `CIC_Port` without
    proofs and with `lean_keep_all`, the target on top of it with proofs, as a module of the
    chain. `Lean_Module.time_check` times the check of one declaration against the current
    environment. (A first version took the `c` into one file and kept their proofs in skip
    mode; but without proofs every batch is checked by its statements, so their proofs were
    never checked, and the cones looked much faster than the chain.)
  - The same declarations cost about the same in a cone and in the chain:
    `ImplAux.NatOp.bitwise_ss` 35.6 s against 34.5 s (one check); `Init.Data.Nat.Bitwise.Basic`
    with proofs, 55 declarations in 30 s on a base of 272 loaded in 13.5 s, against 64 in
    51.7 s in the chain. `ImplAux.Rose.belowOf` (the `Lean.Syntax` work) checks in 0.4 to
    1.8 s in either; it was slow only in a search without the cache.
  - What made `bitwise_ss` slow: reducing `if Nat.succ n = 0 then X else Y` with large branches
    (through `instDecidableEqNat`, `Nat.decEq`, its matcher and the implementation of
    `Bool.rec`), since the checker checks every argument it substitutes. Rewriting with a
    lemma on small branches (`ite_succ_eq_zero`) and splitting off the step on the bits as a
    lemma over variables (`bitwise_bit`) makes the three lemmas check in 8.6 s. The hash of a
    request in the cache now looks at the top 8 levels of a term only (`hash_depth`), which
    took `bitwise_ss` from 15.7 s to 13.5 s before that.
  - Bitwise operations on literals: `land`, `lor`, `xor` (`OAnd`, `OOr`, `OXor`, by HOL's
    `AND`, `OR`, `XOR`), `shiftLeft`, `shiftRight` (`m * 2 ^ n`, `m div 2 ^ n`), from the
    equations of `ImplAux.NatOp` (`bitwise_unfold` by `WellFounded.Nat.fix_eq`, then a step
    on the halves with the bit from comparisons of the remainders with one) and the lemmas
    `nat_and_char` ... `nat_shr_char` of `CIC_Axioms`. `Bitwise.Basic` keeps 64 (43 before),
    `Init.Util` 15 (12), `GetElem` 58 (53): the `_sparseCasesOn` helpers now check.
  - The chain in full mode: 34 modules, 6,345 declarations, 5:23 (`Lean_Init`).
  - Left out of `GetElem` and elsewhere, by cause: `_sparseCasesOn` helpers need
    `Nat.land`/`Nat.shiftRight` on literals, which unfold through well-founded recursion
    (`Nat.bitwise`); `LawfulGetElem` and everything with default tactic arguments needs
    `autoParam`, so `Lean.Syntax`, a nested inductive type.
  - Not done: a faster way past declarations that time out; the modules that were skipped
    (notation, tactics, `List`, ...).
  - Nested inductive types (`lean/ImplGen.lean`, `implNested`; `lean/ImplRose.lean`):
    `Lean.Syntax` is implemented by a rose tree `ImplAux.Rose L N` (leaves and nodes with a
    list of children, a `DPair` over the stage of a `Nat.rec` construction), with its recursors
    through `ImplAux.Rose.rec` and the equations `ImplAux.Iota.<rec>.<ctor>` proved by `rfl` or
    by `Rose.rec_node`. `#port_cone` now writes the constructors, recursor, projections and
    implementations of a target type.
  - Three changes to the semantic checker found by counting the requests of slow lemmas
    (`ImplAux.Rose`): (1) a rule application compares only the major premises when the rule's
    left side differs from the term only there (`s_rule_lhs`): comparing the whole terms
    looped, since their weak head normal form is where the rule is tried
    (`anyTop_pmap` > 9 min to 1.4 s); (2) a request about terms without free variables is
    answered in the empty context (`s_step`, `req_closed`), so that it is cached once and not
    once per context (`emb_dec` 28 s to 9 s); (3) in the generated code, `mapE` returns what it
    does not change as it is (shared, not copied; about 17 %), and the hash of a request looks at
    every entry of its context (key comparisons for `emb_dec` 1.5 billion to 2 million).
    Poly/ML's `=` compares pointers first, so the cache gets that for free.
  - The chain in full mode: 34 modules, 6,656 declarations, 6:27 with `Init.Core`,
    `List.Basic` and `GetElem` searched (`Lean_Init`). `Init.Prelude` 2,204 kept (1,925 before,
    none lost): `Lean.Syntax.node`, `Lean.Name.beq`, `MonadQuotation` and the macro-scope
    functions now check. Still out: `ImplAux.Rose.pmap_dec` and `encdec` (0.6 s and 6 s alone,
    no result within their budget when batches run in parallel), and with them the recursors
    of `Lean.Syntax`; `Rose.rec_node` (too large); `ParserDescr`.
  - Contexts (`tctx` in `CIC_SChk.thy`): a type of their own, a finite map from variables to
    types (HOL-Library's `Mapping`, executable by association lists) with a bound above every
    variable and every free variable of their types, from which new variables are taken
    (`tfresh`); that the bound is one is part of `ctxs`. A request is answered in the part of
    its context that its terms need (`restrict`: the needed variables, and those of their
    types, with the bound computed from what is kept), and the cache is consulted with that
    request (`req_norm`, `schk_norm`). `ImplAux.Rose.emb_dec` 9 s to 1.3 s. The chain by its
    plans: 6,656 declarations, 5:25 with 8 threads.
  - Where the time goes now (`Init.Prelude` by its plan, 74 s): putting the wire data through
    `code_reflect` 39 s (the code generator's translation 28 s, Poly/ML 1.2 s), defining the
    constants 11 s, certifying 16.5 s, of which running the checker is a small part; every
    evaluation translates and compiles the whole checker again (about 85 % of its time). The
    checker reflected once compiles in 1.6 s.
  - Loading without putting the data through the code generator: the checks of a batch are
    compiled once (`ok_entries_w`, `ok_stmts_w` in `CIC_Module`, reflected as `Lean_Checker`), and
    the declarations and proofs of a module are constants without definition (`wires_id`,
    `wexprs_id`) whose code looks up the values that the loader read from the module file
    (`Lean_Blob` in `lean_module.ML`, keyed by module, run and link; a key cannot be given
    another value). What holds of the chain does not depend on these values; that the table
    holds what the file says is trusted, as the code generator is. `Init.Prelude` by its plan
    83 s to 15.5 s; the chain by its plans 5:25 to 1:25 (6,656 declarations, 8 threads).
  - The search too (`accepted_w`, `accepted_stmts_w`; the bounds are integers, since the checker's
    own `nat` is not the evaluation's): `Init.Prelude` searched in 35 s (147 s), 2,257 kept.
    All modules searched again: 6,821 declarations (6,656 before, none lost), 3:18 with 8
    threads. Now in: the recursors of `Lean.Syntax` with their equations (but
    `ImplAux.Iota.Lean.Syntax.node`), `Init.SizeOf` 155 (114), `Init.Core` 1,134 (1,099).
    With the size limit raised (`lean_max_size` 5,000,000; it was there for the code generator,
    which no longer sees the data): `ImplAux.Rose.rec_node` checks in 1.6 s, and with it
    `ImplAux.Iota.Lean.Syntax.node`. The chain: 6,850 declarations, 3:17 searching every
    module. Still out in `Init.Prelude` (39): `Lean.ParserDescr` and what uses it; its
    constructors have two recursive fields (`binary p₁ p₂`), which neither `isLinearRec` nor
    `isNestedTree` in `ImplGen` covers.
  - All 57 exported modules in the chain (the 23 for notation, tactics, `Grind`, `Meta`,
    `Syntax`, `Array`, `Repr`, `ToString`, `Format` were passed over before, for want of
    `Lean.Syntax`): 8,932 declarations, 3:59 with the new ones searched. Complete: `MetaTypes`
    (469), `Control.State`, `Control.Do`, `ByteArray.Bootstrap`, `String.Bootstrap`. Most left
    out in `Tactics` (231), `Format.Basic` (130), `Notation` (125), `Grind.Interactive` (97),
    `Conv` (67), `Repr` (66).
  - Types with several recursive fields in a constructor (`ImplGen.implMultiRec`): what was
    left out above came almost all from `Lean.ParserDescr` (13 constructors, up to two
    recursive fields; every `syntax` declaration is one) and `Std.Format` (8, `append` has
    two). Implemented as the subtype of the trees of `ImplAux.Rose` in which every node has as
    many children as its constructor has recursive fields (`ImplAux.Rose.Sub`, `Wf`): every
    constructor a node, labelled with its number and other fields; `rec` by
    `ImplAux.Rose.recW` (`rec` at the motive for every proof of `Wf`), the children taken
    apart by their length (`caseNil`, `caseCons`); the equations by one application of
    `recW_node` each (from `rec_node`). The generic part is written once in `ImplRose.lean`;
    the generated terms name the label type and its selector (`ImplAux.Label`, `ImplAux.Sel`),
    which brings the recursor of `ParserDescr` from 179,000 to 11,000 nodes (unshared), and use
    `And.left`/`And.right`, not projections, since the checker has none out of propositions.
    The chain: 10,021 declarations (8,932), none lost, all searched in 5:55 (24 threads); by
    the plans 3:44 with 8 threads, modules 212 s in all, `Init.Prelude` 40 s (23 s). Every
    module now complete but `Init.WF` (2 out) and `Array.GetLit` (1).
  - The last three: `Acc.below` (for `Acc.brecOn`, `Acc.below.casesOn`) is implemented in
    `Impl.lean` by `Acc.rec` into `Prop`, which computes by `ImplAux.Iota.Acc.intro`; it
    eliminates into every sort, its recursor by `Acc.rec` as well. `List.drop.eq_def`: the
    environment of the export imports more than the chain, and its version of this equation is
    that of `Init.Data.List.TakeDrop`, with a private constant of that module; a constant of a
    module outside the chain is now written with the first module that needs it
    (`Modules.foreignDeps`; this is the only one). Every module of the chain is complete:
    10,030 declarations.
  - The code equations of the reflected checks (`ok_entries_w` and the others) are dropped
    after `code_reflect`: every evaluation translated the whole checker again (about 1 s, which
    was then thrown away), now 0.1 s. `Init.Prelude` by its plan 40 s to 22 s; the chain by its
    plans 3:44 to 1:27 (`Lean_Init`, 8 threads), modules 212 s to 78 s in all. Still on the
    full checker: `ok_ax`, `defn_expr` and the porting evaluations, in about 12 links.
  - `Init.Data.Nat.Lemmas` as a further root (`Modules/Lean_Lemmas.thy`): 29 modules more
    (`Bool`, `Int` with its order and division, the order classes, `gcd`, `omega`), all
    complete but `Init.Data.Nat.Lemmas` (761 of 765). The chain: 13,381 declarations; 3:03
    with the new ones searched (24 threads). Left out: `Nat.sub_max_sub_left` and
    `Nat.sub_min_sub_left` with their auxiliary proofs, made by `omega`: 2.3 million nodes
    unshared (9,000 shared), above `lean_max_size`; with the limit raised they check, in about
    36 s for the two.
  - Why they cost so much (profiled on their cone, 39.5 s): names were hashed through
    `String.explode`, every character built bit by bit (now by the codes of the literal,
    `hash_name_code`: 30.6 s); the module file shares subterms, but the loader (`ml_wexpr`) and
    `expr_of_w` converted a shared subterm wherever it occurs (now once each, through a table:
    `share_conv`, `expr_of_w_m`; 26.6 s). Then the checker itself: substitution built unshared
    terms, and every request computed the free variables of its terms by a walk over the whole
    term. Now terms in code are a representation (`cexpr`, `Port/CIC_Tm_Code.thy`, through
    `setup_lifting`) whose compound nodes carry their hash, free variables, largest free
    variable and loose bound; instantiation and abstraction return untouched subterms as they
    are. The one logical change: `tfvs` is a set (`restrict` takes a set). The cone: 15.8 s.
    The chain (`Lean_Init`, 8 threads, against `212e919` under the same conditions):
    evaluations 54.7 s to 29.2 s, but 3:37 to 3:35 in all; compiling and theorem building
    grew by about 9 and 10 s. Most of the 194 s of module time is now outside the checker.
  - By a plan the loader no longer prepares the search (phase 1: the candidate environments,
    compiled, with their theorems); the wires and the bases of the links are compiled together,
    once per run, and batches are larger (`lean_plan_batch_size`, 120,000 nodes; the search
    keeps 30,000). The chain: 3:35 to 1:29 (`Lean_Init`, 8 threads), modules 194 s to 71 s, of
    which evaluations 25 s. Defining the constants without the kernel's dependency check
    (`Defs`, which goes over all definitions each time) would save another 9 s; not taken.
  - `Init.Data.Nat.Lemmas` complete (765 of 765): the two theorems by `omega` and their
    auxiliary proofs are in its plan, with `lean_max_size` raised to 50,000,000 for that module
    only (`Modules/Lean_Lemmas.thy`); about 1 s more. The chain: 13,385 declarations.
  - Families of types (`ImplGen.implFamily`, the generic part in `lean/ImplRose.lean`, section
    "Families"): indexed families, mutual groups, any number of recursive fields. Every
    constructor of the group is a node of `ImplAux.Rose` with its other fields as label and its
    recursive fields as children; every node has a signature (which type of the group, at
    which indices: `out`), and a type at its indices is the subtype of the trees in which every
    node has as many children as its constructor has recursive fields, each of the signature
    the constructor gives it (`inp`), and whose root has that signature (`Fam`). The
    recursors are `recI` at a motive by signature; at a node the motive at its own signature is
    carried to the one in the subtype along the proof (`atNode`, by `Eq.rec`, which the checker
    takes as its minor premise); their equations hold by `recI_node`. A survey of `Init` and
    the parts of `Std` loaded with Lean: every inductive type already had a recipe but
    `Std.DTreeMap.Internal.Impl` (its sort `max (u+1) (v+1)`, not `u+1`, which the older recipes
    want) and `Std.Tactic.BVDecide.BVExpr` (indexed); the new recipe takes both, and Lean's
    kernel accepts what it generates for them and for test types. It is the last of the recipes
    in `Modules.generate` and `ImplGen.prepare`, so nothing in the chain changes. A cone of test
    types (an indexed vector, a mutual pair, a binary tree, `Fin2`, a mutual indexed pair)
    checks completely here, with the equations' proofs and functions by `brecOn`.
  - Rules for inductive families (`s_rule_red`, `s_rule_lhs`, `s_eqs` in `CIC_SChk.thy`): the
    equation of a recursor at a constructor states the indices as terms in the fields
    (`Vec.rec … (n + 1) (cons a v) = …`), not as binders. The binders are now the leading
    arguments, as many as the statement has binders that are not fields (`tpis`), and the left
    side is compared with the term argument by argument where they differ (it was the major
    premise only). The loader's `rule_of` counts the leading arguments that are bound
    variables. Soundness: one new lemma (`s_eqs_sound`); the chain is unchanged.
  - `implFamily` in place of `implMultiRec` (removed, with the trees of a fixed number of
    children in `ImplRose.lean`): `Lean.Name`, `Lean.ParserDescr`, `Std.Format`, `Lean.RArray`,
    `Nat.Internal.Linear.Expr` now by families. Not `List`: the trees of the implementation have
    lists of children, so `List` by them is circular; tried, every module of the chain then
    searched into its time limits, since everything on lists was left out. `List` stays with
    `implLinearRec`, which takes nothing else now; `Lean.Syntax` with `implNested`. The chain
    searched again keeps the same 13,130 declarations (apart from the constants of the
    recipes); 13,412 with them, by the plans 1:29 (8 threads), as before within the noise.
  - Module files and plans as files of their theories: the chain loads a module by
    `lean_plan "…/X.plan"` and `lean_module "…/X.sexp"` (`CIC_Module.thy`, `lean_module.ML`),
    load commands, so that the files are sources of the session and a new export or plan
    rebuilds `Lean_Init` by itself (the 172 files are listed by `isabelle build -n -l`). A
    module is named after its file (`Init_Prelude`). To search again:
    `isabelle build -c -o lean_search Lean_Init`; a search writes `X.plan.new` beside a plan
    that is there (a file of the theory must not change while it is loaded), which then
    replaces it. A module without a plan has no `lean_plan` until its plan is written (to
    `lean_plan_dir`, default `../plans`). The survey and the tests still use the ML functions
    (`load`, `load_plan`).
  - Nested types by families, in place of `implNested` (removed): the nested occurrences of a
    group (`List I`, `Option I`, `List (Nat × I)`, `List (Option I)`, `Array I` with its
    `List I`) are its auxiliary types, members of the family with the constructors of their
    types (`List.cons`) as nodes; any number of nested fields next to direct ones, and mutual
    nested groups. A field of an auxiliary type stays a value of it (`List (Impl.Tr α)`); its
    tree is the value encoded (`ImplAux.Enc`, by the recursor of the container), the recursors
    decode it (`ImplAux.Dec`, by `recI`) and cast their result along the proofs that encoding
    and decoding give back what there was (`ImplAux.EncDec`, `ImplAux.DecEnc`); the equations
    take the casts apart by `ImplAux.Rose.cast_arg` and `cast_cast` (`ImplRose.lean`). The
    nodes of every constructor (`ImplAux.Node`) and the motive and node function of the
    recursors (`ImplAux.RecM`, `RecNd`) are constants, which keeps the proofs below the size
    limit. `ImplGenTest.lean` adds seven nested groups and `Lean.Syntax`; a cone check
    (`lean/ConeNest.lean`, untracked) takes all 143 generated declarations of four of them and
    `Lean.Syntax`, with evaluations by `rfl` through nested recursors.
  - The equality of cached terms in the generated code is ML's (`CIC_Tm_Code.thy`), which takes
    a term that is the same object as equal at once: the derived equality walked equal terms in
    full, 40 % of the time of `Init.Prelude` with the nested equations, and the equation of
    `Lean.Syntax.rec` at `node` took 22 s more there (in the cone, where the dependencies are
    statements, much less). The chain: all 86 modules complete, 13,479 declarations (49 more:
    the new constants of the recipe), by the plans 1:33 (8 threads; 1:29 before), evaluations
    32.6 s, with `Init.Prelude` in smaller batches (since removed, below).
  - The rest of the recursive data types:
    - Containers with indices (`Vec I n`): an auxiliary type is its type at its parameters, with
      indices like a member of a family; `Enc`, `DecEnc` and the recursors of the auxiliary
      types take them.
    - Containers that are nested themselves (`PersistentArrayNode`, `TaggedText`): such a
      container with its own nested occurrences, which are auxiliary types of the group too, is
      encoded as one unit, by the recursors of the container with all their motives.
    - Fields at a function (`β k` with `β := fun _ => Json`, the tree maps of `Std`) are read
      after beta reduction.
    - All 84 recursive, indexed, mutual or nested types not in `Prop` of Lean and `Std` (apart
      from `Nat` and `List`) are now implemented by `implFamily`, `Lean.Json`,
      `Lean.PrefixTreeNode`, `Lean.Elab.InfoTree` and `Lean.Widget.MsgEmbed` among them; none
      has a recursive field under a binder. `ImplGenTest.lean` adds `Vec` nesting, a nested
      container and these four. Cone checks (untracked `lean/ConeVec.lean`, `lean/ConeUR.lean`):
      all 92 and 77 generated declarations, with evaluations by `rfl`.
  - The loader's order (`sort_cands`, `lean_module.ML`): a declaration that refers to a
    recursor comes after its rules (`Enc` of a nested type computes with the recursor of its
    container), and the rules of a group of recursors (those that equations mention together)
    come after all equations of the group: checked after them, an equation no longer sees
    through the recursors. Both orders were a matter of luck before; in a cone with the
    container in the same module the first failed, and the second with a nested container.
  - Speed, from a sub-agent's investigation of the slow equation of `Lean.Syntax.rec` at `node`:
    it was not slow by itself (0.4 s now); all equations of implemented types were checked
    before the rules they compute with, and a third of the time went to hashing the names of
    constants on arbitrary-precision integers. The hash of a literal is now a fold on machine
    integers in the generated code (`CIC_Wire.thy`), and with the order above `Init.Prelude`
    takes 14.9 s (21.5 s) with the usual batch size. The chain by the plans: 1:23 (8 threads),
    evaluations 21.6 s, module time 66 s.
  - The chain past `Nat`, in steps (`Modules.roots`): `Init.Data.List.Lemmas` (26 modules), then
    `Init.Data.Array.Lemmas`, `Init.Data.Int.DivMod.Lemmas`, `Init.Data.Fin.Lemmas` (32), all
    complete: 144 modules, 22,213 declarations, by the plans with proofs 3:34 (8 threads).
    - A step is searched in its own session, `Lean_Frontier` (`Frontier/`), on top of
      `Lean_Init` built without proofs by its plans (`isabelle build -o lean_skip_proofs
      -o lean_search Lean_Frontier`, about a minute for the base); a complete step moves to
      `Lean_Init` (`Modules/Lean_List.thy`, `Lean_Array.thy`).
    - Projections out of other propositions with one constructor (`h.1` of
      `h : ∃ h : a ∈ l, p ⟨a, h⟩`, where the witness is a proof), in values and statements,
      are written by the recursor into `Prop` (`Modules.unfoldPropProjs`).
    - A private auxiliary constant of a module that comes later in the chain is written with
      the first module that needs it, as one of a module outside the chain.
    - Sizes: the export writes the size of every declaration with sharing (`(size c n)`, the
      distinct subterms), and the loader takes its batches and its limit by them instead of
      counting its terms as trees. The proofs by `omega` that were "too large" (up to 11 million
      nodes as trees) have below 20,000 distinct subterms and check as they are; the raised
      limits for them are gone. Batches of 10,000 by the plans (1:32 for the base then, against
      1:42 at 40,000 and 1:33 at 5,000) and 2,500 in a search; a search of the second step
      took 3:06 against 5:01 before.
  - Two more steps, both complete: `Init.Data.UInt.Basic` (5 modules), and
    `Init.Data.List.Sort.Lemmas` with `Init.Data.Vector.Lemmas` (48): 197 modules, 28,158
    declarations. `Init.WFExtrinsicFix` has one theorem that takes about 80 s (past the time
    limit of a search; not a loop).
  - No plans: a module is checked in full, and a declaration that does not check ends the build
    with its name (`lean_module` without `lean_plan`); a search (`lean_search`) is only on
    request. Without proofs, every declaration is taken as a statement. The export writes the
    size of a statement alone too, for that.
  - Tried and undone (branch `memo-two-stage`): the cache of requests comparing keys in two
    stages, by their parts with the terms as objects in memory, then by structure. Alone,
    `Init.WFExtrinsicFix` took 63.5 s against 79.5 s; but the whole chain with proofs took 7:53
    against 7:02, likely from garbage collection rather than from comparisons, which are not
    the root cause of the slow declarations.
  - Findings on the way: a reflected constant is still translated by the code generator unless
    its code equations are dropped afterwards (20 s against 0.06 s per evaluation on a 62,000
    node constant); nesting one `let` per shared subterm in an evaluated term is quadratic
    (16,000 bindings: 106 s).
  - `Init.WFExtrinsicFix` (106 s in the chain) was slow because substitution did not keep the
    sharing of its input: `cinst` (`bopen`) rebuilt a shared subterm containing the variable
    once per path to it, so that opening a few binders of the `WellFounded.fix` machinery made
    results of up to 24 million fresh nodes, and the cache of requests then compared such
    copies as trees (one comparison: 822 million node pairs, 10 s). `cinst` and `cabs` now
    remember within a call what they made of each node at each depth (`pmemo`,
    `CIC_Tm_Code.thy`). The hash of a term now counts universe levels and the flag of a `let`,
    which removed the collisions in the cache. The loader no longer walks HOL terms for the
    names a declaration mentions (`cand_refs`, `sort_cands`, `statements`, a fifth of the
    time): the reader collects them on the graph of the module file (`refs` of
    `Lean_Exec.const`), as raw names (the walk had them escaped, so that non-ASCII names never
    matched). The module: 24 s; the chain with proofs: 3:19 against 7:15.
  - Two more steps, both complete with their proofs at the first attempt:
    `Init.Data.Ord.Basic`, `Init.Data.Int.LemmasAux`, `Init.Data.BitVec.Bootstrap` (485
    declarations, `Lean_Ord`), then every module of `Init` whose imports were in the chain (104
    modules, 4,743 declarations, `Lean_Ready1`; among them `Grind`, the `Float` model,
    `ByteArray`, `Hashable`, `Task`). The chain: 304 modules, 33,386 declarations, 5:19 with
    proofs. That is 302 of the 653 modules of `Init` and about half of its declarations (none
    yet of `Std` or `Lean`).
  - **All of `Init`**: every one of its 653 modules is in the chain (`Lean_Ready2` to
    `Lean_Ready5`, taken in the order of the export), 65,877 declarations, 10:32 with proofs at
    8 threads. Two are known failures, taken by their statements (`lean_skip_proofs` around the
    module, with a note in the theory): `Init.Data.SInt.Lemmas` (does not finish with its
    proofs, caches of millions of entries) and `Init.Data.Range.Polymorphic.SInt` (runs out of
    memory); both work with bounds such as `2^63` of signed integers. Slowest with proofs:
    `Init.Data.BitVec.Lemmas` 34 s, `Init.Data.String.Lemmas.Pattern.String.ForwardSearcher`
    30 s. On the way: the hash tables of the generated code grow no further than 2^21 buckets
    (the 32-bit Poly/ML limits arrays), and the certification of a batch has a time limit
    (`lean_certify_seconds`, 120 s), past which the module ends with the batch named.
  - **All of `Init` with its proofs**, no known failures left: 653 modules, 65,879
    declarations, 9:41 at 8 threads. The two known failures were the checker's: a term with
    free variables was taken as a possible literal (`s_nat`), so that `toNat x + 32768` was
    unfolded through every `Nat.succ` to find it was none (now refused at once, as by Lean's
    `has_fvar` test); and applications were compared one partial application at a time
    (`s_shape`), so that `omega`'s `rfl` steps compared `Int.add (-2^31)` against
    `Int.add (-2^31+1)` as functions, at a new variable, down to `x - 2^31` against
    `x - (2^31-1)` (now by spines, head and arguments, as Lean's `is_def_eq_app`; this also made
    the chain faster). `Nat.gcd` is an operation on literals now too (`OGcd`, with its equations
    from `ImplAux.NatOp` and `nat_gcd_char`), as in Lean's kernel. Found with cones of single
    declarations on an image of their base, and a temporary trace of the stack of requests.
  - Tried on the way and dropped: comparing keys through a table of pairs of nodes, per cache
    or per comparison, and hash-consing the nodes that an operation builds. A table searched by
    pointer under a structural hash degrades when a term holds many equal copies, which is
    exactly the case here (Poly/ML cannot hash pointers); the cause had to go, not be coped
    with. Probes for this are on the branch `eq-probe` (worktree `CIC-probe`).
- **Sessions** (`ROOT`): the theories are in four directories, one session each, so that a
  change rebuilds only what lies above it.
  - `Base/` (`CIC_Base`, image): type theory, the semantics, the checker with its soundness
    proof, and reading environments from Lean.
  - `Model/` (`CIC_Model`, image, about 10 s): the model of an environment, built step by step.
  - `Port/` (`CIC_Port`, image, about 5 s): base environment, bridge, axioms, setup
    (`lean_port.ML`, `lean_setup.ML`).
  - `Tests/` (`CIC_Tests`, about 80 s): the exported environments, checked and ported.
  - `Modules/` (`Lean_Init`, image, about 9.7 min with proofs at 8 threads, all of `Init`):
    modules of Lean's library as a chain.
  - Each session has a timeout of about twice its expected time in `ROOT`, which takes
    precedence over `-o timeout`.
  - `Frontier/` (`Lean_Frontier`): the next modules of the chain while they are searched.
  - `isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC_Tests` builds everything; after a change
    to a test or to the porting code, only the sessions from there on are rebuilt. A theory of
    another session is imported by its qualified name (`CIC_Port.CIC_Axioms`), and tests refer
    to exports as `../export/...`.

### A broad sample

`Survey2.thy` (not part of the session; from `lean/Survey2.lean`) takes the first 150 theorems of
`Init.Data.Nat.Basic` in alphabetical order, with everything they depend on: 591 items.

- At first 574 checked; 12 were structures in `Prop` (type classes such as `Std.Antisymm`,
  `Subsingleton`, `NeZero`, `LawfulBEq`), which the model does not support directly.
- These are now implemented like the other propositions, and the implementations are generated:
  `lean/ImplGen.lean` produces, for a structure in `Prop` whose fields are proofs, the type,
  constructor, projection functions, `rec` and `casesOn`. With that, 639 of 639 placed items
  check (15 s).
- 5 items could not be placed because they need quotients: `funext` (through `Quot.sound`) and
  four that use it. `funext` is now added as an axiom that holds in the model (see below), so
  only `Quot.liftOn`, which nothing else uses, stays out.

A technical note: ML code that is generated statically (`@{code ...}`) for an environment of
this size fails without a message; evaluation that generates code dynamically works.

### What the ported theorems rest on

- `ZFC_in_HOL`;
- two axioms in `CIC_Sets.thy`: the universes are closed under dependent function spaces
  (`U_Pi` and the three with it) and under dependent pairs (`U_Sigma`);
- the code generator (`eval`).

### What does not work yet

- Inductive types: not through containers that are mutual groups, and not with recursive fields
  under binders (no type of Lean or `Std` has either); mutual or nested inductive predicates,
  and inductive propositions that eliminate into `Type` other than the ones implemented by hand.
  Types in `Sort u` that may be propositions (`PEmpty`) only by hand.
- A ported statement cannot mention a generated inductive predicate: the bridge has no HOL
  description of it. It can be used inside proofs, or characterised by ported theorems as is
  done for `Nat.le`.
- Recursors of structures (`PProd.rec` and so on) are dropped from the environment; a
  declaration that uses one is rejected.
- Statements are restated automatically only for `+`, `*`, `-`, `≤`, `<`, `≥`, `>`, numerals up
  to 32, `¬` and `≠` on `Nat`. Other operations through type classes (`/`, `%`, `^`, `min`, `==`,
  `∣`) still need a wrapper written on the Lean side, or an entry added to `Ops.lean` and its
  three tables (`wrapType`, `opLemmas`, `operations` in `lean_setup.ML`).
- The setup for an export that uses these operations takes about a minute, of which 25 s is
  porting the constants and their theorems.
- The bridge handles only constants without universe parameters.
- The test theories and the survey read their exports and plans without Isabelle tracking the
  files (the chain does, by `lean_plan` and `lean_module`): after a new export, the theory has
  to be edited to be re-run.
- The module data in the generated code comes from a table filled by the loader (`Lean_Blob`),
  which is trusted; a check that the table agrees with the file, or a verified reading of the
  file, would remove that.
- The bridge cannot describe an equation between propositions, or a statement that quantifies
  over predicates and compares them.

## Plan

No specific target has been named yet, so the order follows what Lean's `Nat` library needs.

Done from the previous plan: the remaining connectives, structure recursors, projections of
structures in `Prop`, bridge rules for the connectives, `Nat.le` with the order theorems, and
generated encodings of inductive predicates, and statements without type classes for the basic
operations of `Nat`.

1. **More operations in statements**
   - Division, modulo, power, `min`/`max`, divisibility, boolean equality: one entry each in
     `lean/Ops.lean` with the theorems that determine it, and a rule in `CIC_Axioms.thy`.
   - Equations between propositions, and statements that quantify over predicates.

2. **Speed**
   - Each `eval` on the larger environments takes 10 to 20 s, mostly recompiling the environment.
     Compile once per theory and reuse.
   - The evaluations that still go through the full checker (`ok_ax`, `defn_expr`, porting)
     could be reflected once too, as the checks of a batch are.
   - The chain's module time (66 s): about 23 s reading files and preparing candidates, 22 s
     evaluations (the walk of the wire hash is the largest part), the rest definitions and
     theorems.

3. **Recursive data types**
   - Recursive fields under binders (`Nat → I`) would need trees with infinitely many children,
     not the finite trees of `ImplRose.lean`: a primitive of the model, as for `Acc`. No type of
     Lean or `Std` needs it.
   - Inductive predicates that are mutual or nested, and propositions that eliminate into
     `Type`.

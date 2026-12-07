# mlcheck: an experimental Lean kernel checker in Standard ML, on SAWCore-style terms

A standalone type checker, in plain Poly/ML, for the Lean declarations that our exporter writes
as s-expression module files (`lean/Dump.lean`, used by `cic-tools3/ConeModules.lean`).
It reads a `.sexp` module and says, for each declaration, whether it type checks. It does not use
Isabelle, the Isabelle checker, or its logic.

## Files and how to run

| file | what |
|---|---|
| `util.sml` | hashing, growable arrays, hash tables on integers / any key, name interning, cache counters |
| `config.sml` | run settings |
| `level.sml` | universe levels: hash-consed, a complete decision procedure for `<=` |
| `term.sml` | terms: hash-consed nodes with nonces, type slot, named variables, free variables, generations, substitution, level instantiation |
| `tc.sml` | environment, whnf (beta, zeta, delta, iota, quotients, projections, Nat literals), type inference, definitional equality |
| `inductive.sml` | recursors generated from the inductive types (mutual, nested with auxiliary types), compared with the declared ones |
| `loader.sml` | s-expression reader, checked construction of input terms, declaration checks |
| `main.sml` | driver: a list of module files, checked in order in one environment |
| `load.sml` | `use`s the sources |
| `run.sh` | `run.sh <list> [maxheap] [seconds]`: runs plain `poly.exe` with `--maxheap`, `--minheap`, one GC thread, under `timeout` |
| `chain_runs.sh` | `chain_runs.sh <list> <work dir> [budget s]`: a long list as a sequence of runs under the time cap, each starting from the Poly/ML saved state of the one before |
| `make_lists.sh` | writes `lists/core.txt` (the Init core, `export/mod`), `lists/core_statements.txt`, `lists/chain.txt` (core by statements + `mod8`) |
| `core_order.txt` | the order of the core modules (from the `lean_module` lines of `Modules/Lean_*.thy`, in the order of session `Lean_Init`) |
| `tests/sanity.sexp` | hand-written declarations that must check and that must fail; `tests/sanity_list.txt` runs it (and `recs.sexp`) after `Init.Prelude` |
| `tests/make_rec_tests.py` | writes `tests/recs.sexp`: small inductive types with correct recursors and wrong ones (a swapped rule, large elimination of a two-constructor `Prop`, a wrong K flag) |

A list file has one module file per line (Windows paths, as `poly.exe` reads them), dependencies
first. A line `statements <path>` loads that module with its theorems taken by their statements
(definitions, inductive types and statements are still checked): a quick base for later modules.

Environment variables: `MLCHECK_DECL_SECONDS` (time limit of one declaration, default 30),
`MLCHECK_TEMP_LIMIT` (proof-tier nodes / cache entries before that tier is dropped, default 1 000 000),
`MLCHECK_ENV_CACHE_LIMIT` (environment-cache entries / nodes before they are dropped, default 2 000 000),
`MLCHECK_GC_DECLS` (a full GC and the live heap printed every n declarations), `MLCHECK_VERBOSE=1`,
`MLCHECK_ERR_DEPTH`, `MLCHECK_TRACE=<declaration>` (its defeq calls that take over 0.3 s printed),
`MLCHECK_PROFILE=<declaration>` (its unfoldings by constant and iota steps by recursor counted),
`MLCHECK_BUDGET` (seconds after which no new module is started) with `MLCHECK_PROGRESS` (a file that
gets the number of list lines done), `MLCHECK_SAVE` / `MLCHECK_LOAD` (save the checked environment as
a Poly/ML saved state at the end / start from one), `MLCHECK_OUT` (results file: `M` module lines, `F` failures, `T` timeouts, `S` slow
declarations), `MINHEAP` (default 2G).

    ./make_lists.sh
    MLCHECK_OUT=C:/tmp/core.tsv ./run.sh lists/core.txt 4G 600

## The input

Each module file is one list: `(L i ...)` levels and `(E i ...)` expressions, numbered and shared
within the file (de Bruijn `bvar`, `sort`, `const` with levels, `app`, `lam`, `pi`, `let`, `natlit`,
`proj`; string literals were already expanded by the exporter into `String.ofList` of `Char.ofNat`;
binder names and binder info are not exported), and the declarations `axiom`, `def` (with its
reducibility hint), `thm`, `opaque`, `quot`, `ind` (parameters, indices, constructors, recursive flag),
`ctor`, `rec` (with its rules: constructor, number of fields, right-hand side), and `size` lines
(ignored). Names are strings or `(u <utf-8 bytes>)`.

Two properties of the files mattered:

- The core (`Init`, `Std`, `Lean` parts that the chain needs: `CIC/export/mod`, 655 modules) is not in
  `mod8`; the `mod8` modules sit on top of it (as the Isabelle chain sits on `Lean_Init`).
- A file is not in dependency order for a linear reader: the exporter writes `Impl.X` (our
  implementation of `X`) before `X`, and `Impl.X` mentions `X`; a recursor's rules mention the
  recursor. The checker therefore defers a declaration that meets an unknown constant until that
  constant is declared (later in the file), and adds a recursor before converting its rules.

## Design

### Terms (SAWCore's invariants, adapted)

SAWCore (`Term/Raw.hs`, `Term/Functor.hs`, `SharedTerm.hs`, `Cache.hs`, `Unique.hs`):
`STApp {stAppIndex, stAppHash, stAppVarTypes, stAppTermF, stAppType}`, hash-consed in a shared
context; `Variable VarName Term` (a unique `VarIndex` plus the type) is both free and bound variable;
`Lambda x ty body` / `Pi x ty body` bind a `VarName`; instantiation (`scInstantiate`,
`scBetaNormalizeAux`) substitutes variables by index, renaming a binder only when its variable occurs
free in the range of the substitution; memo tables (`IntCache`) are keyed by `stAppIndex`.

Here (`term.sml`):

```
datatype term = T of {id, h, node, fvs, lp, ty: term option ref, gen: int ref}
and node = Sort of level | Const of name * level list | Var of int * term * term option
         | App of term * term | Lam of term * term | Pi of term * term | Let of term * term
         | Lit of int | Proj of name * int * term
```

| SAWCore | here |
|---|---|
| `stAppIndex` from `getUniqueInt`, hash-consing in the `SharedContext` | `id` (nonce) from a counter; every node is made through tables keyed by the node with its children's nonces. Two nodes in the tables are the same object iff they are syntactically equal, so equality is `id = id` and every memo table is keyed by nonces (pairs of nonces for definitional equality; nonce, variable and nonce for instantiation) |
| `stAppType :: Either Sort Term` | `ty`, a slot on the node. For input nodes it is filled when the node is built and checked (building an input node is checking it, as SAWCore's certified constructors do). For nodes made by reduction or substitution it is filled on first demand and then kept (computing types of every intermediate node eagerly would double the work of whnf). The type of a `Sort` is computed, not stored, as SAWCore's `Left Sort` |
| `Variable VarName Term`, `Lambda x t u` | `Var (id, type, value)`; `Lam (v, body)` with `v` a `Var` node. Free and bound variables are the same nodes; no de Bruijn indices. `value` is for `let`: a let-bound variable carries its value and whnf unfolds it (Lean's zeta for local definitions) |
| `stAppVarTypes` / `freeVars` | `fvs`, the sorted ids of the free variables (also those of variable types), to skip closed subterms in substitution and to detect capture |
| `scInstantiate`, freshening on capture | `substMany`/`substGo`: simultaneous substitution of variables by id, a per-call memo by nonce; under a binder the binder's variable is renamed (fresh negative id) only if it occurs free in the substituted terms; a binder whose type changed is rebuilt and its occurrences mapped to the new variable node (as SAWCore re-binds `x` to `Variable x t1'`) |
| `alphaEquiv`, `VarCtx` in `scConvertible` | equality by nonce is syntactic. Alpha-equivalence is mostly syntactic too, because input binders get canonical ids: a binder's variable id is 1 + the largest binder id inside its body (so alpha-equivalent input terms are one node, and an inner binder never captures an outer variable). Where binders still differ, definitional equality renames one binder's variable to the other's (`b2[v2 := v1]`, when `v1` is not free in the other term) or opens both with one fresh variable |
| `Term/Certified.hs`: `hashMapTFM`, keyed on `(TermF, type)`; a term may be ascribed a type convertible to but different from its computed one (`scmAscribe`), and then is another term | one table keyed by the node alone, no type in the key, no ascription. *Deliberate:* Lean's kernel has no ascription; the type of a Lean term is a function of the term (and of the environment, which only grows), so the type adds nothing to the identity. Keying by the node is what SAWCore's `appMapTFM` does for applications with their default type; here it holds for every kind of node |
| `appMapTFM`: `scApply` looks up the pair of child indices *before* computing the type; other nodes compute the type first and look up `(TermF, type)` | every kind of node is looked up before its type is computed or checked (`checked` in `loader.sml`). *Deliberate:* with no type in the key nothing needs to be computed first, and a hit also skips the check (a node in a table is well typed) |
| certified constructors everywhere: reduction and instantiation build their results with `scmApply` etc., which check the argument type (`scmSubtype`) and compute the type of every new node | input nodes are built checked; nodes made by reduction, substitution and level instantiation are built unchecked, and their type slot is filled on first demand. *Deliberate:* these operations preserve types (subject reduction), as Lean's kernel assumes; checking and typing every intermediate node would multiply the cost of whnf. Measured over the core: 87.0 M nodes made, 7.2 M type slots ever computed (8 %) |
| `scValidTerms`, `restoreSharedContext`: indices made after a checkpoint are marked invalid, `filterTFM` removes them from the app cache, a stale term in use is an error (`StaleTerm`) | three generations with their own tables (permanent, environment cache, proof tier); a generation is dropped by replacing its table. *Deliberate:* SAWCore's rollback also rolls back declarations, so later terms can become ill typed and must be refused; here the environment only grows, so a dropped node is still well typed and may stay in use (it only loses sharing: an equal node made later gets another nonce). Replacing a table is O(1) where filtering is O(table) |

Level instantiation (`instLevels`) keeps variable ids; with named variables it is a plain map with a
memo by nonce. Universe levels are hash-consed as well; level equivalence is decided by `<=` both
ways, which is complete: `imax` is removed by case splits on parameters (p = 0 or p = q+1), after
which a level is a max of `param + k` and constants (`level.sml`).

### Checking

- Input nodes are converted bottom-up, each in the context of the variables of its loose bound
  variables (memo per file: closed nodes by index, open ones by index and the nonces of those
  variables). Each is built by a checked constructor (`cApp`: the function's type whnf's to a Pi
  whose domain is defeq to the argument's type; `cVar`: the binder type is a type, a let value has
  the binder type; `cPi`: the body is a type; `cProj`: the structure, the index, no data out of a
  proof; constants: declared, right number of levels; universe parameters: declared).
- Invariant: every node in a table is well typed (in the context of its free variables, which carry
  their types). Nodes come only from checked input or from type-preserving operations, and
  speculative constructions (eta, structure eta, K) are guarded by the needed type checks first. So a
  checked constructor that finds its node in a table skips the check: hash-consing is also the memo
  of checking.
- Declarations: the type is a type; a definition's / theorem's / opaque's value has a type defeq to
  the declared one; a theorem's statement is a proposition. Definitions are unfolded by delta with
  Lean's lazy delta reduction (heights from the hints, `abbrev` highest); theorems and opaques are
  not unfolded (their values are not kept).
- whnf: beta (several arguments at once, one simultaneous substitution), zeta (`let`, let-bound
  variables), delta, iota (recursor rules; major premise to whnf; Nat literals as `Nat.zero` /
  `Nat.succ`; structure eta for a structure-like major premise; K for K-recursors), `Quot.lift` /
  `Quot.ind` on `Quot.mk`, projections of constructor applications, and Lean's Nat literal
  extension (`Nat.add sub mul div mod gcd pow land lor xor shiftLeft shiftRight beq ble log2`,
  `Nat.succ` on literals) with arbitrary-precision integers.
- Definitional equality (after Lean 4's `is_def_eq_core`): nonce equality; sorts by level
  equivalence; literals; binders; proof irrelevance (the type of the type is `Prop`); whnf_core; lazy
  delta with the same-head shortcut; constants, projections, applications; eta for functions;
  structure eta; unit-like types; `Nat.succ` against literals.
- Inductive types: the type is a telescope of the declared parameters and indices ending in a sort.
  Constructors: parameters as the inductive's, fields in the inductive's universe unless it is a
  `Prop`, the types of the mutual block (consecutive `ind` lines) only strictly positively, the
  result the inductive applied to exactly the parameters, and indices not mentioning the block.
- Recursors (`inductive.sml`, after Lean 4's `inductive.cpp` and its elimination of nested
  inductives): for the block of the recursor's type, nested occurrences (an inductive `J` of another
  block applied to parameters that mention the block, e.g. `Array Syntax`) are replaced, in
  discovery order, by auxiliary types made of `J`'s constructors at those parameters, which are
  searched in turn (`List Syntax` inside `Array.mk`). The nested parameters must not mention field
  variables. In the extended block: strict positivity of every field (nested occurrences included,
  through their auxiliary types); the elimination universe (large elimination unless the result
  may be `Prop` and the block has more than one type, or more than one constructor, or one
  constructor with a data field that is not an index of its result); the K flag (one type in
  `Prop`, one constructor, no fields). Then motives, minor premises (fields, then induction
  hypotheses for the recursive fields), the recursor types and the rules (`fun params motives
  minors fields => minor fields ihs`), translated back from the auxiliary types to the nested
  occurrences; the recursor of the k-th auxiliary type is `<first type>.rec_k`. The declared
  recursor must have the same numbers of parameters, motives and minors, the same K flag and the same
  universe parameters (one more exactly when large), a type defeq to the generated one, and the same
  rules (constructor, number of fields, right-hand side defeq). This runs in the proof tier and the
  tier is dropped afterwards, because the terms about undeclared auxiliary types are not well typed.

### Caches and memory: two tiers, three generations of nodes

Caches (whnf, whnf_core, defeq, instantiate, unfold of a value at levels, types) come in two tiers:

- the **environment tier**: what is computed while the environment is built (statements,
  definitions and their values, inductive types, recursor rules) about nodes of the environment. Its
  results are moved to their own generation of nodes. It is kept across declarations and modules,
  and dropped (entries and their nodes) only when it passes `MLCHECK_ENV_CACHE_LIMIT`;
- the **proof tier**: everything computed while a proof is checked (`Config.inProof`), and anything
  about temporary nodes. It is dropped with the temporary generation after a proof, once that
  generation passes `MLCHECK_TEMP_LIMIT` nodes (so the unit is a batch of proofs, up to ~1M nodes).

Nodes are in one of three tables (`gen`): permanent (2: the environment: statements, definition
values, inductive and recursor data), environment cache (1), temporary (0: proofs). Input converted
outside proofs is permanent at once; proof terms are temporary. Types computed for permanent nodes
go to generation 1, and their slots are emptied when generation 1 is dropped. After a drop, the
per-file memo of converted input forgets the entries that were temporary. A dropped node that
something still referred to would only cost sharing (an equal node made later gets another nonce),
not soundness: nonce equality implies equality, never the converse.

## What is implemented, trusted, or missing

Checked: everything listed under "Checking". "ok" for a declaration means its type and value were
built through the checked constructors and the value's type is definitionally equal to the
declared type, in the environment of the declarations before it.

Recursors are now generated and compared (above), and reported as `ok` when they match; nested
positivity and the large-elimination conditions are checked with them. A constructor's own check
accepts a nested occurrence; its positivity is checked when the block's recursor is (a bad one makes
the recursor fail).

Trusted (reported as `trusted`, not as `ok`):

- **quotients**: the four fixed kernel declarations `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`
  are taken as given (their types are checked to be types; they are not compared with the kernel's
  fixed types), with the reduction rules of `Quot.lift`/`Quot.ind` built in.

Taken from the file without a check: the `isRec` flag of an inductive (used to decide which
types are structure-like, for structure eta and projections), and which `ind` lines form a mutual
block (consecutive lines; the exporter writes a block that way).

Not handled:

- string literals as such (the exporter writes none); `Nat` literal extensions that Lean has and that
  were not needed (e.g. `Nat.decEq` via `Nat.beq` is covered; `String` ones are not).
- `lazy_delta_proj_reduction` and Lean's caching of failures of the same-head shortcut (here all
  defeq results, true and false, are cached by pairs of nonces anyway); the defeq checks are in a
  slightly simpler order than Lean's. Lean's guard that Nat literal reduction is not tried on terms
  with free variables (`reduce_nat`: `if (has_fvar(e)) return none`) is implemented, counting only
variables without a value (Lean substitutes let values, so a let-bound variable is not one): without it,
  forcing the arguments of `Nat.add (toNat x) 32768` to whnf evaluated it in unary, which made the
  4 SInt timeouts (`Int{32,64}.instRx{c,i}HasSize_eq`, 2^31 steps); with it the module
  `Init.Data.Range.Polymorphic.SInt` takes 0.3 s instead of 146 s, and no other heuristic was
  needed to clear the timeouts.
- the placeholder `Sort 0` for a left-out proof (`proofsOf` in the exporter) is reported as
  `statement only`, not checked.

When a declaration fails, it is still added (by its type, if that converts) so that what follows is
checked relative to it; its dependents can then also fail as "unknown constant" if its type did not
convert. A failure is checked once more with all caches and temporary nodes dropped; a different
answer is counted ("failures checked again with empty caches"), as it would mean something cached
was wrong.

## Results

All runs: plain `poly.exe` 5.9.2 (x86_64), `--maxheap 4G --minheap 3G --gcthreads 1`, under
`timeout` (at most ~10 minutes), time limit 20 s per declaration, on a machine where a large
Isabelle build was running at the same time (timings are therefore noisy).

### Sanity test (`tests/sanity_list.txt`: `Init.Prelude`, then `tests/sanity.sexp`)

All 12 cases come out as intended: `good.id`, `good.two_plus_two` (`Nat.add 2 2 = 4` by `rfl`, Nat
literal extension), `good.lvl`, `good.proof_irrel` (`a = b` for proofs `a b` by `rfl`),
`good.eta` (`f = fun x => f x` by `rfl`) check; `bad.forall_p` (`fun p => p : forall p, p`),
`bad.two_plus_two` (`2 + 2 = 5` by `rfl`), `bad.app` (`Nat.succ Prop`), `bad.ty`
(`Prop : Prop`), `bad.lvl` (undeclared universe), `bad.eq_succ` (`f = Nat.succ` by `rfl`) and
`bad.unknown` (a missing node) are rejected.

### Running all of `mod8`: what had to change

Getting through the whole chain under the 4G cap needed these changes (each found from a run
that ran out of store):

- **Free-variable lists shared.** `union` returns one of its arguments when it is the result;
  before, every open node had its own copy of a list as long as its binder nesting.
- **Memo of open input nodes keyed by a hash-consed context prefix.** A key listing the variables
  of the node's loose bound variables was quadratic under long let chains; a key by the whole
  context lost sharing, and a heavily shared definition (`Set.Iic.instCompleteLattice`) was walked
  as a tree. The key is now (index, id of the innermost variables the node depends on), with
  contexts hash-consed as cons cells and prefix ids memoized.
- **whnf_core as a loop of single steps,** caching only the result for the term asked about (each
  cached intermediate step was a stack frame; Poly/ML keeps stacks in the heap).
- **Resource limits inside a declaration,** checked with the time limit (every 4096 steps of
  whnf, defeq, substitution, level instantiation and input conversion): stack over 400 MB, more than
  6 M nodes made, a Nat literal result over 2^26 bits (or a `Nat.pow` result over 2^28), heap in use
  over 3.2 GB. A declaration stopped this way counts as a timeout; the run goes on.
- **Saved states and memory.** Data loaded from a Poly/ML saved state lives in permanent memory
  areas and seems to count against the heap cap without being reclaimed, so a run that starts
  from a state has less room: a declaration that checks in a fresh process
  (`Mathlib.CategoryTheory.WithTerminal.Cone`, 8.9 s) ran out of store after a state load. The
  chain therefore uses smaller cache limits (proof tier 300 K, environment caches 400 K), shorter
  windows (300 s), and retries a failed run once from the same state.

### Results over the core and all of `mod8`

All 5 882 modules (the 655 core modules, then the 5 227 `mod8` modules in `modules.txt` order),
every declaration with its proof, in one environment, as 19 chained runs
(`chain_runs.sh lists/all.txt <dir> 300`; each run stops starting modules after 300 s and saves the
environment as a Poly/ML state that the next run loads; `--maxheap 4G`, one GC thread, 20 s per
declaration; no run had to be retried). Wall time 18:37 to 20:31 (1 h 54 min), of which 5 650 s
checking and the rest saving and loading states. Totals by `summarize.sh`:

| | modules | declarations | ok | trusted | failed | timed out | checking time |
|---|---|---|---|---|---|---|---|
| core | 655 | 67 709 | 67 705 | 4 (the quotient declarations) | 0 | 0 | 139 s |
| `mod8` | 5 227 | 207 762 | 207 734 | 0 | 0 | 28 | 5 510 s |

- **ok** means checked: the type and the value were built through the checked constructors and the
  value's type is defeq to the declared one; for recursors, generated from the inductive block and
  matched (types and rules); 0 declarations are left trusted in `mod8`. The roots of the cone,
  `Main` (5), `GRHBridge` (28) and `GRHPort` (98), are all ok.
- **The 28 timeouts** are proofs that did not finish in 20 s (27 at the time limit, 1 at the 6 M
  node limit): `CategoryTheory.Limits.colimitLimitToLimitColimit_surjective`; 3 in
  `New.Exchange.GridParameters`; and 24 heavy statements of the `Lib.*`/`New.*` part, e.g.
  `TwistingData.root_lemma`, `isCrystalline_of_trace_limit`, `exists_model`. They are neither
  accepted nor rejected. A declaration that timed out is still added by its statement, so what
  depends on it was checked relative to it (no failure followed from them).
- **The environment after all of it** is the Poly/ML saved state `D:\Code\mlcheck_states\mod8_all.state`
  (3.5 GB; made by this build of the sources, which it contains); the per-run results
  (`run<k>.tsv`, `run<k>.log`) are beside it in `D:\Code\mlcheck_states\results`. To check more
  modules on top of it: `MLCHECK_LOAD=D:/Code/mlcheck_states/mod8_all.state ./run.sh <list>`.
- Recursors: all of them are generated and compared (608 in the core); nested ones such as
  `Lean.Syntax.rec_1`/`rec_2` included. `tests/recs.sexp` checks that a swapped rule, a large
  eliminator for a two-constructor `Prop` and a wrong K flag are rejected.
- The SInt timeouts of the first version are gone (Lean's `reduce_nat` guard, see above).

Earlier results, before these changes, follow.

### The core: `lists/core.txt` (655 modules of `CIC/export/mod`, all proofs checked)

| | |
|---|---|
| declarations | 67 709 |
| ok (type and value checked) | 67 093 |
| failed | 0 |
| timed out (20 s) | 4 |
| trusted (recursors, quotient) | 612 |
| time | 286 s (of which `Init.Data.Range.Polymorphic.SInt` 146 s) |

The 4 timeouts are `_private.Init.Data.Range.Polymorphic.SInt.0.Int{32,64}.instRx{c,i}HasSize_eq`
(the Int16 versions check in about 20 s); they need something about the 32/64-bit ranges to be
computed, and the checker gets there more slowly than Lean (no `lazy_delta_proj_reduction`, defeq
order simpler than Lean's). Slowest single declarations otherwise: 3 to 5 s
(`BitVec.resRec_true_iff._proof_1_4`, `Array.findFinIdx?_append`, `List.Perm.pmap`).
Slowest modules: `Init.Data.BitVec.Lemmas` 11 s (2 091 declarations), `Init.Data.Array.Extract`
6 s, `Init.Data.BitVec.Bitblast` 4 s. `Init.Prelude` (2 727 declarations) takes 1 s.

### The `mod8` chain: `lists/chain.txt` (the core by statements, then `mod8` in `modules.txt` order)

The core loads by statements in 28 s (21 239 definitions / inductives checked, 45 858 theorems by
statement). Then, within the 10-minute cap, the first **1 973 of the 5 227 `mod8` modules** were
checked with all their proofs:

| | |
|---|---|
| declarations | 88 777 |
| ok | 87 639 |
| failed | 0 |
| timed out | 0 |
| trusted (recursors) | 1 138 |
| time | 565 s |

The run stopped at the time cap (after `Mathlib.CategoryTheory.Shift.Quotient`, module 1 973), not
at a failure or at the memory cap. The small modules named in the task: `Mathlib.Tactic.Inhabit`
1/1, `Mathlib.Data.Set.CoeSort` 1/1, `Aesop.BuiltinRules` 3/3 ok. Slowest declarations:
`TensorProduct.map_map_comp_assoc_eq` 9.5 s, `DirectLimit.lift₂_def` 6.7 s,
`CategoryTheory.Functor.map_shiftFunctorComm_hom_app` 6.0 s. To get further, the chain has to be
split into runs (a prefix by statements and a window with proofs, as `statements` lines allow).

An earlier chain run had 4 453 failures from module 1 344 on (and ran out of memory at module
1 885, before the generation of the environment caches existed). They came from a bug in the
integer hash table: growing it reversed the buckets, and a constant added twice (every recursor:
once before its rules, once with them) could then be found by its older entry, a recursor
without rules, so iota stopped. Which entry won depended on the number of insertions before, so
it showed only after enough proofs had been checked. Fixed (`IHT.update` replaces; growing keeps
order); every failure is now also checked again with all caches dropped, and in the runs above
that never changed an answer.

### Caches

Hit rates over the full core run (both tiers together):

| cache | key | hits / lookups |
|---|---|---|
| type slot (infer) | node | 63 % (12.5 M / 19.7 M) |
| unfold (value of a constant at levels; recursor rules at levels) | const node; rule and const node | 99 % (5.0 M / 5.0 M) |
| defeq | pair of nonces | 32 % (0.62 M / 1.94 M) |
| whnf | nonce | 20 % (0.69 M / 3.4 M) |
| whnf_core | nonce | 12 % (2.5 M / 20.9 M) |
| instantiate (b[v := a]) | body, variable, argument | 3 % (0.12 M / 3.1 M) |
| hash-consing | node | 56.4 M of 143.4 M constructions found an existing node; 87.0 M nodes made |
| level equivalence | pair of level nonces | (not counted) |

Hash-consing doubles as the memo of checking: a checked constructor that finds its node skips the
check (every node in the tables is well typed).

### Memory, before and after separating environment and proof caches

Same input (the first 140 core modules, through `Init.Data.Array.Lemmas`, all proofs), live heap
after a full GC every 250 declarations (`MLCHECK_GC_DECLS=250`; MB, nodes in thousands):

| declarations | before: live MB | before: perm / temp nodes | after: live MB | after: perm / env-cache / temp nodes |
|---|---|---|---|---|
| 1 500 | 74 | 56 / 196 | 77 | 49 / 87 / 196 |
| 7 500 | 290 | 241 / 1 081 | 150 | 210 / 325 / 88 |
| 13 500 | 583 | 395 / 2 404 | 301 | 343 / 498 / 440 |
| 15 000 | 121 | 446 / 58 | 242 | 384 / 564 / 103 |
| 19 500 | 749 | 609 / 2 611 | 469 | 515 / 817 / 750 |
| 21 500 | 609 | 659 / 1 395 | 573 | 552 / 871 / 624 |

Before: one temporary generation for everything outside the environment, dropped with all caches
only when it passed 3 M nodes; the caches were not split, so whnf / defeq results about the
environment were lost at every drop, and proof terms stayed until the next drop: the live heap
swung between ~120 and ~750 MB. After: proofs and their cache entries are dropped after each
batch of ~1 M nodes (7 drops instead of 2), so the peaks are lower (~470-580 MB); the environment
caches and their results stay (generation 1), which raises the floor (~240-450 MB) until they reach
their limit (2 M entries or nodes) and are dropped with their nodes. Permanent nodes are fewer
(552 K vs 659 K), because types computed for environment nodes now go to generation 1. Over the
full core: live heap 166 MB after 5 000 declarations, 400-900 MB from 20 000 on, one drop of the
environment caches at about 57 000 declarations (1.87 M to 0.22 M nodes). Over the chain, the
permanent generation reached 5.4 M nodes (heap ~2.2-3.7 GB) at module 1 973 of `mod8`; the
permanent part (statements and definition values of everything loaded) is what grows without
bound and would need a heap beyond 4 GB, or a more compact node, for the whole chain.

## Obstacles met

- Linear order of the files: `Impl.X` before `X`, recursor rules mentioning the recursor, the
  window between an `ind` line and its constructors (deferral; a structure question about an
  inductive whose constructor is not declared yet raises "unknown" rather than answering no).
- Poly/ML on this machine: with parallel GC threads a run failed at random ("Run out of store") at a
  few hundred MB; with one GC thread it still did, rarely, while the other build was at its peak,
  until the heap was committed up front (`--minheap`).
- The hash-table bug above, found by tracing definitional equality in a failing and a passing state
  (`MLCHECK_TRACE=<declaration>`).
- Proofs that need a lot of computation (the SInt range sizes) are slow without Lean's finer
  heuristics.

## What would be needed next

1. (done) Recursors generated and compared; nested positivity and large elimination checked.
   Still taken from the file: `isRec` and the grouping of mutual blocks; the quotient
   declarations are trusted.
2. (the timeouts are cleared by the `reduce_nat` guard) The rest of Lean's defeq heuristics (`lazy_delta_proj_reduction`, failure caching, the order of
   checks), for the SInt timeouts and the slow declarations.
3. (done for this export: all of `mod8` in 19 runs) A smaller permanent generation would make longer runs possible: drop definition values that are never unfolded, a more compact
   node (fvs lists are the largest field), or keep only statements of modules far back; then split
   the 5 227 modules into runs that each fit the time cap, each starting from a base loaded by
   statements.
4. Eager type slots for nodes made by reduction, if the SAWCore invariant is to hold literally
   (today they are filled on first demand).

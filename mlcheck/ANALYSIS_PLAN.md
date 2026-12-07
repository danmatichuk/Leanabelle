# Analysis plan for mlcheck

This plan is for later: what to measure about mlcheck, and in what order. The results so far
are in `README.md` (section "Results"). This plan does not repeat them.

## Inputs to use

- **The `mod8` results:** from the export of 6 Dec 02:08, in `D:\Code\mlcheck_states\results\`.
  - Each `runN.tsv` has a line per module:
    `M module decls ok fail timeout trusted by-statement seconds`.
  - It also has a line per declaration that timed out: `T module name seconds`.
  - `summarize.sh` gives the totals.
- **The saved state:** `D:\Code\mlcheck_states\mod8_all.state`. It holds the whole checked
  environment and the code it was built with.
- **`mod8` changed after these results.** It was re-exported on 6 Dec, about 21:00, with the
  fixed `KernelReductionSplit` re-proofs. Use one export for all comparisons. Compare checksums
  with the earlier one, kept at
  `C:\Users\user\AppData\Local\Temp\claude\1390e6f29ae89f4b\f6a671e9-6930-43bf-9b1f-73da9a40e03b\scratchpad\mod8.before.md5`,
  to see which modules differ.

## Rules for the runs

- One heavy run at a time: no mlcheck run during an Isabelle chain run or a large Lean run.
- Use a watchdog on each run.
- Keep mlcheck at its 4G heap cap unless a step below says otherwise.
- `chain_runs.sh` holds a lock, so two chains cannot start at once.

## 1. mlcheck against Lean's own kernel

The question is how mlcheck's time compares with Lean's kernel on the same declarations.

- **Replay in Lean.** Replay the `mod8` cone through `Environment.replay` (as `lean4checker`
  does). That is Lean core plus the 207,762 `mod8` declarations.
  - Record the time per module, on one thread, so it lines up with the `M` lines.
  - Also record the time of each declaration above a threshold (say 100 ms).
- **What to report:**
  - total time, and time by module group (core, Mathlib, `Lib.*`, `New.*`);
  - the ratio mlcheck/Lean per module, with the largest ratios listed;
  - Lean's time for each of the 28 declarations mlcheck stopped. That tells whether they are
    heavy for any kernel or slow only in mlcheck.
- **Caveat:** Lean's kernel uses native Nat/GMP and its own caches, and includes its
  defeq heuristics. Note these where a ratio is large.
- **Also:** the per-declaration figures of our Isabelle checker for the same declarations, where
  cone or chain logs have them (`on the side, done in …`). This gives a three-way comparison on a
  sample.

## 2. Where mlcheck's time goes

- **Profile two runs:**
  - a typical run;
  - the run with the slowest modules (from the `M` lines, sorted by seconds).
- **Split the time:**
  - input reading and conversion;
  - infer;
  - whnf, split into delta, beta, iota and projection steps;
  - defeq;
  - recursor generation;
  - garbage collection.
- **Write the profile to a file.** Poly/ML's own profiling output is not readable in this setup.
- **For the 10 slowest declarations that did finish:** count the defeq calls, the unfoldings
  by constant, and the reduction steps. `MLCHECK_TRACE=<declaration>` gives the trace.

## 3. Caches

For each of the three generations (permanent, environment cache, per-proof temporary), measure:

- lookups, hits, and entries;
- nodes made, kept and dropped;
- heap at the end of each module.

Then:

- **Test the departures from SAWCore's `TermFMap`** that the README justifies. For each, find
  the cases where it costs a computation or a lookup SAWCore's design would avoid.
- **Lazy type slots:** measure how often the type slot of a node made by reduction is
  filled, and what eager filling would cost (README item 4 under "What would be needed next").
- **Hash-consing:** measure how much of the run is spent in it.

## 4. The 28 declarations that hit a limit

For each one:

- **Run it alone** from the saved state with a longer limit, up to 300 s (one at a time, with
  a watchdog). Did it finish, and in how much time and heap?
- **Classify it** from its trace:
  - a missing defeq heuristic (lazy delta with projections, failure cache, order of checks);
  - large Nat computation;
  - plainly large proof terms.
- **Compare** with Lean's time from step 1.

Fix by kind, then rerun only the affected modules from the saved state.

## 5. Soundness

- **Negative tests:** export small Lean files with altered declarations and check each one is
  rejected. The alterations to cover:
  - a wrong proof, and a wrong type;
  - a universe mistake;
  - a non-positive inductive, and large elimination where it is not allowed;
  - a wrong recursor rule, and a bad projection;
  - an unfolded `opaque`, and a bad Nat literal.
  - Mutate real `mod8` declarations too: swap arguments, change a universe level.
- **What is still taken from the file:** the `isRec` flag and the grouping of mutual blocks.
  Either check them, or show they cannot change the result.
- **The quotient declarations:** check that their 4 declarations match Lean's fixed ones exactly.
- **Review the trusted base:** list every place a declaration is added without a full check, and
  every limit that ends in "timeout" rather than "fail". A timeout must never let a proof through.
- **Compare with Lean on what is accepted:** every declaration mlcheck accepts is accepted by
  Lean's replay in step 1, and the reverse except for the 28.

## 6. Memory and scale

- Peak heap per run, and the size of the saved state after each of the 19 runs.
- **Find where the permanent generation's space goes**, by field. The README notes
  free-variable lists were the largest before they were shared.
- **What a single run over all of `mod8` would need**, and what would get it there:
  - drop definition values that are never unfolded;
  - make the nodes more compact;
  - keep only the statements of modules far back.
- Why a run that starts from a saved state seems to have less room (see "Running all of `mod8`"
  in the README).

## 7. Parallelism

- Declarations within a module are independent once the environment before them is built.
  Measure how much a checker of proofs in parallel would gain:
  - the time in proofs against the time in statements and definitions, from the profile;
  - whether the per-proof temporary generation can be one per thread.
- Poly/ML threads share the heap. Estimate the peak heap with N proofs in flight.

## Output

- **Results:** a section in `README.md` per step, with the commands used and where the raw
  data are kept (`D:\Code\mlcheck_states\analysis\`).
- **Tables:** keep the numbers in TSV files beside the logs, so summaries can be redone.
- **Commits:** nothing is committed without asking first.

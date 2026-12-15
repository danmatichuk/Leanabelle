# Leanabelle: Lean 4 proofs checked in Isabelle/HOL

> **Note on AI use.** Nearly all of the code and documentation in this repository, including
> the proofs, was written by AI (Claude Code), working under human direction. For an overview
> of the trust base, see [What is trusted](#what-is-trusted) below.

Leanabelle checks Lean 4 environments, with their proofs, by a type checker for Lean's type
theory that is defined in Isabelle/HOL and proved sound there, and carries the checked theorems
over to HOL. A Lean theorem about, say, natural numbers becomes a HOL theorem about HOL's
natural numbers, resting on HOL, `ZFC_in_HOL` and a few axioms about universes, but not on Lean.

It checks all 653 modules of Lean's `Init` with their proofs (65,879 declarations, about ten
minutes at 8 threads), and was used to check a Lean proof of the generalized Riemann hypothesis
on top of Mathlib (about 5,200 further modules) and to carry its statement over to HOL
([grh-isabelle](https://github.com/danmatichuk/grh-isabelle)).

## Approach

**Type theory and model** (`Base/`). `CIC.thy` defines Lean 4's terms and kernel rules. Their
semantics (`CIC_Sem.thy`) interprets terms as sets of `ZFC_in_HOL`: `Prop` as the two truth
values, `Sort (u+1)` as a universe `U u` (`CIC_Sets.thy`), functions as set-theoretic functions,
proofs as a single element.

**The checker** (`CIC_SChk.thy`). A semantic checker for Lean's typing judgements, including
definitional unfolding, beta, eta, structure eta, `let`, literals, and the recursors of the
primitive types. It is proved sound against the model directly (`CIC_SChk_Sound.thy`,
`schk_sound`): if it accepts a term at a type, the term's value lies in that type in every model
of the environment. There is no metatheory of Lean (no subject reduction, no strong
normalization) between the checker and the model.

**Environments, step by step** (`Model/`, `Port/CIC_Entries.thy`). A model of an environment is
extended one declaration at a time, each step keeping the invariant `inv` (the model is valid):

- a definition or theorem, by the value of its body once it checks (`inv_step`); a theorem is
  then kept by its statement only (`inv_thm`, `inv_entries`), so that later proofs refer to it
  by name and no proof term stays in the theory;
- a structure, by nested dependent pairs of its fields (`inv_struct`);
- an axiom, with a HOL proof that it holds in the model: `propext`, `funext` (which Lean proves
  from quotients), `Classical.choice` (HOL's choice), `Quot.sound`;
- a few types given directly in the model: `Nat` and `Eq`, `Acc` (accessibility, for
  well-founded recursion), `Quot`, `PEmpty`, and W-types (`CIC_W.thy`, on a copy of their trees
  that the universes contain, `CIC_W_Copy.thy`).

**Inductive types by implementation** (`lean/Impl.lean`, `lean/ImplGen.lean`,
`lean/ImplRose.lean`). Apart from the primitives above, the model has no inductive types.
Every other inductive type of the export is replaced by an implementation: ordinary Lean
definitions for the type, its constructors and its recursor, generated on the Lean side
(propositions by impredicative encodings, enumerations and sums as tagged pairs, recursive,
indexed, mutual and nested types as well-founded trees), together with the equations by which
the recursor computes, which the checker then uses as rewrite rules. Nothing about the
implementations is trusted: each one is checked here against the type that Lean gives the
constant it stands for, and each equation is checked as a theorem.

**Export** (`lean/`). Lean commands write environments as S-expressions with shared subterms:
`#port_modules` (`Modules.lean`, run by `Export.lean`) writes Lean's library module by module;
`#port_cone` (`ConeExport.lean`) writes what some declarations need, from all modules;
`#port_cone_modules` (`ConeModules.lean`) writes the modules of a library cut down to what some
theorems need, through their statements and proofs. The exporter also restates statements
without type classes (`Ops.lean`, `Targets.lean`), since `n + m` in Lean is an application of
`HAdd.hAdd` to instances.

**Loading as a chain** (`Port/lean_module.ML`, `Modules/`). Lean modules are loaded like
theories: one theory or more per group of modules, each extending the chain's environment and
its validity theorem. A module's declarations are sorted by dependency and checked in batches;
the checks run as code generated from the checker's HOL definition, compiled once per run.
A *plan* (`plans/<module>.plan`) lists the declarations of a module to load; a module without one
is loaded whole, and a declaration that does not check stops the build with its name.

**Porting to HOL** (`Port/CIC_Bridge.thy`, `Port/lean_port.ML`, `Port/lean_setup.ML`). A checked
Lean theorem whose statement has a HOL counterpart becomes a HOL theorem (`Lean_Port.port`):
`Nat` is `nat`, functions are functions, the connectives and quantifiers are HOL's, and further
types can be registered by an embedding into their set in the model (`[lean_emb]`), as
`grh-isabelle` does for Lean's real and complex numbers. Lean definitions can become HOL
definitions with the translated body, or constants characterized by ported theorems.

## What is trusted

A HOL theorem ported from a checked environment rests on:

- **Isabelle**: its kernel and the axioms of Pure and HOL.
- **`ZFC_in_HOL`** (AFP): its axiom, the type of sets.
- **Universes**: two axioms about `U` (`Base/CIC_Sets.thy`): `U` is a hierarchy of transitive
  sets closed under dependent function spaces and containing the natural numbers, and closed
  under dependent pairs. W-types need no axiom of their own: a copy of their trees is in the
  universes by these (`Model/CIC_W_Copy.thy`), and the model of W-types is built on it (the trees
  themselves need not be, `WTypes/Independence`). Such a hierarchy exists if
  there are infinitely many inaccessible cardinals, which is the strength of Lean's own type
  theory; it does not follow from `ZFC_in_HOL`.
- **The code generator and Poly/ML**: the checker runs as generated code, and its results enter
  the logic through the oracle `Code_Generator.holds_by_evaluation`. What this covers is set out
  below: most of the code comes from proved code equations; the ML pieces written by hand that
  are trusted are listed there.

Not trusted: Lean (its elaborator, kernel and libraries), the exporter, the generated
implementations, the plans, and the loader's choices of what to load and in which order. If any
of these is wrong, a declaration fails to check, or a different (still checked) environment
results.

Three build options trade checking for speed: `lean_skip_proofs` (theorems by their statements
only), `lean_fast_forward` (what a previous run certified is not checked again) and `lean_trust`
(nothing checked). Each one is an oracle of its own and shows in `thm_oracles` of everything
that depends on it.

### How the checker runs as code

Checking an environment is a proof by evaluation: a HOL proposition such as "these entries check
against this environment" is evaluated by the code generator, and holds by its oracle if the
evaluation returns `True`. That code comes in three kinds.

**Proved code equations (the usual way).** The checker (`schk`) and everything it runs on are
HOL definitions. The code generator runs them through code
equations, each of which is a HOL theorem: the defining equations, or lemmas marked `[code]` that
give a faster form with a proof that it computes the same. These include:

- abstract code types with proved operations: names as string literals of the target language
  (`Code_Name_Literal.thy`); terms as a representation whose nodes carry their hash, free
  variables and loose bound variables (`cexpr`, `Port/CIC_Tm_Code.thy`, by `setup_lifting`);
  contexts as finite maps (`tctx`); environments as search trees (`Port/Code_Senv_Wire.thy`,
  `Port/Code_Venv.thy`);
- normalizing a request to the part of its context it needs before answering it (`req_norm`,
  `schk_norm`), proved to give the same answer;
- the environment of each link of a chain, as a constant whose code equation is the theorem that
  it is the environment of a compiled base (`wenv_exts`).

**Unusual but proved conventions of the loader** (`Port/CIC_Module.thy`, `Port/lean_module.ML`).
Two conventions keep large environments fast. Neither changes what is proved.

- *Compile once, then drop the equations.* The checks of a batch (`ok_entries_w` and the others)
  and the environment of each link are compiled into ML structures once, by `code_reflect`, from
  their proved code equations. The equations are then declared unimplemented, so that later
  evaluations call the compiled structure instead of translating the checker again. The code is
  the one generated from proved equations, compiled earlier.
- *Lean's terms never become HOL terms.* A module's declarations and proofs are not written into
  the theory as HOL terms, which would be far too large. They are arguments of the evaluated
  proposition only through two constants without definition, `wires_id key` and
  `wexprs_id key`. What evaluation establishes is a statement about whatever those constants
  denote (that the declarations under one key check with the proofs under another), which gives
  `∃ps. ok_entries C es ps`, and that is all the model needs (`inv_entries_ex`). The proof
  terms are existentially quantified away, so no proof term appears in any theorem.

**Trusted ML written by hand** (`code_printing`). Here the code of a HOL constant is ML written
by hand, and the code generator takes it on trust. In each case the constant has a simple HOL
definition, and the ML is meant to compute the same value faster, or with a side effect that
does not change the value.

- *The module data* (`Lean_Blob`, `Port/lean_module.ML`): `wires_id` and `wexprs_id` are looked up
  in a table that the loader fills from the module file. Evaluation is sound only if a key stands
  for one value throughout a build. The table refuses a second value for a key; each evaluation
  that reads proofs gets a fresh key, whose proofs are in the table only while it runs and which
  can never be given a value again.
- *Memoization.* `smemo T h f k = f k` (`Base/CIC_SRun.thy`, the cache of the checker's requests,
  through `schk_m T C = schk C`) and `pmemo`, `pmemo2`, `pmemoE` (`Port/CIC_Tm_Code.thy`, the
  caches of substitution and of term equality) are identities in the logic. Their ML
  (`SMemo`, `SMemo2`, `PMemo`) keeps hash tables of earlier results, keyed by ML equality on the
  key, or by pointer for nodes, which the table keeps alive. Trusted: that a lookup returns `f k`.
  (`pmemo2` runs `f ()` directly for the first uses of its table and through the table after that;
  either way the result is `f ()` or what the table kept for it.)
- *Pointer equality.* `cptr_or a b f = (a = b ∨ f ())` is computed as pointer equality or `f ()`.
  That is the same value at its uses, where `f ()` is `a = b`.
- *Primitive functions:* hashes as ML on machine integers and string bytes (`hmod`,
  `hash_wlit`), and equality of `cinfo` (the data kept at a term's node) as ML's `=`. What is
  relied on is less than agreement with the HOL definitions: a hash only has to be a function of
  its argument, since equal terms then get equal data, and a lookup that finds a hash also
  compares the keys.
- *Side effects around an identity:* `pmark`, `ctx_seen`, `dnote`, `dsec` and `pbuilt` return
  their argument, and record progress, measurements or debugging output on the way.

## Limitations

- A ported statement can mention only types with a HOL counterpart (`Nat`, functions, `Prop`, and
  types registered by an embedding) and constants without universe parameters. It cannot mention
  generated inductive predicates, state an equation between propositions, or quantify over
  predicates and compare them. Statements with type classes have to be restated over plain
  constants on the Lean side (`#port_dump`, `Ops.lean`, or wrappers written by hand).
- Inductive types: not with recursive fields under binders (`Nat → T`), not through containers
  that are mutual groups, no mutual or nested inductive predicates, and inductive propositions
  that eliminate into `Type` only where implemented by hand. No type of Lean's `Init` or `Std`
  needs more.
- A batch whose certification takes longer than `lean_certify_seconds` (120 s by default) stops
  the build; a proof that is too large or too slow to check may need to be proved again in
  smaller pieces on the Lean side.

## Layout and sessions

| Session | Directory | Content |
|---|---|---|
| `CIC_Base` | `Base/` | the type theory, the semantics, the checker and its soundness proof, reading exports |
| `CIC_Model` | `Model/` | the model of an environment, step by step; `Acc`, `Quot`, `PEmpty`, W-types |
| `W_Independence` | `WTypes/Independence/` | that closure under W-types does not follow from the other universe axioms |
| `CIC_Port` | `Port/` | the base environment, the loader, the bridge to HOL, the axioms of the model |
| `Lean_Init` | `Modules/` | all of Lean's `Init`, as a chain of modules |
| `CIC_Tests` | `Tests/` | small exports (in `export/`, written by `lean/`), checked and ported |
| `CIC_PIDE_Base` | | `ZFC_in_HOL` with the library theories the others import, as a base for interactive work |

`tools/make_chain.py` generates the sessions of a chain over an export of `#port_cone_modules`
(for a library on top of `Init`, such as Mathlib).

## Building

Needs Isabelle with the AFP entry `ZFC_in_HOL`. Register the checker's options once:

    isabelle components -u <checkout>/isabelle-component

Then

    isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC_Tests

builds the sessions up to `CIC_Port` as images and runs the tests. `Lean_Init` needs the modules of
Lean's `Init` exported first (not checked in), with Lean as in `lean/lean-toolchain`:

    cd lean
    for m in Dump Impl ImplRose Ops ImplGen Targets Modules; do LEAN_PATH=. lean -o $m.olean $m.lean; done
    LEAN_PATH=. lean Export.lean          # writes ../export/mod

and then `isabelle build -d <afp>/thys/ZFC_in_HOL -d . Lean_Init`.

With `CIC_HEAPS=<dir>`, a build writes its heaps there (for a second checkout whose sessions have
the same names, see `isabelle-component/etc/settings`).

## License

BSD 3-Clause ([LICENSE](LICENSE)), except as listed in [NOTICE](NOTICE). The exports in `export/*.sexp`, which contain declarations of Lean's core library, are under
the Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)), as Lean is.

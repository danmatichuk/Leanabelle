# Leanabelle: Lean 4 proofs checked in Isabelle/HOL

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
  well-founded recursion), `Quot`, `PEmpty`, and W-types (`CIC_W.thy`).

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
- **Universes**: three axioms about `U` (`Base/CIC_Sets.thy`: `U` is a hierarchy of transitive
  sets closed under dependent function spaces and containing the natural numbers, and closed
  under dependent pairs; `Model/CIC_W.thy`: closed under W-types). Such a hierarchy exists if
  there are infinitely many inaccessible cardinals, which is the strength of Lean's own type
  theory; it does not follow from `ZFC_in_HOL`.
- **The code generator and Poly/ML**: the checker runs as generated code, and its results enter
  the logic through the oracle `Code_Generator.holds_by_evaluation`.
- **The loader's table of module data** (`Lean_Blob` in `Port/lean_module.ML`): the declarations
  and proofs of a module are HOL constants without definition (`wires_id`, `wexprs_id`) whose
  generated code looks up the data the loader read from the module file. That evaluation proves
  only true things requires each key to stand for one value throughout a build. The table refuses
  a second value for a key; each evaluation that reads proofs gets a fresh key, whose proofs are
  in the table only while it runs and which can never be given a value again.

Not trusted: Lean (its elaborator, kernel and libraries), the exporter, the generated
implementations, the plans, and the loader's choices of what to load and in which order. If any
of these is wrong, a declaration fails to check, or a different (still checked) environment
results.

Three build options trade checking for speed: `lean_skip_proofs` (theorems by their statements
only), `lean_fast_forward` (what a previous run certified is not checked again) and `lean_trust`
(nothing checked). Each one is an oracle of its own and shows in `thm_oracles` of everything
that depends on it.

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

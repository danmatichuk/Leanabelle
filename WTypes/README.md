# W-types and the universe axioms

The model's universes `U n` rest on six axioms: `U_trans`, `U_step`, `U_omega`, `U_Pi`, `U_Sigma`
(`Base/CIC_Sets.thy`) and `U_W` (`Model/CIC_W.thy`), which states that the set of well-founded
trees of a W-type with labels and arities in `U n` is in `U n`. This directory asks whether `U_W`
can be dropped.

## Results

**`U_W` does not follow from the other five** (`Independence/W_Independence.thy`, `U_W_not_derivable`). From a
family of universes `K` that satisfies the five axioms and is also closed under subsets (as the
intended `V_κ` for inaccessibles `κ` are), it builds a family `M` that satisfies the five but not
`U_W`: the W-type of the natural numbers is not in `M 0`. The five axioms build only full function
spaces and full sums, never subsets, so the set of trees need not be there. That no proof of
`U_W` from the five exists then follows if such a `K` exists (ω inaccessibles); this last step is
argued, not formalized.

**A copy of the trees is in `U n`** (`Universes/W_From_Universes.thy`, `W_copy`), from the five axioms only.
Iterating the functor `P X = Σa∈A. (B a → X)` ω times gives `Π i∈ω. Pⁱ 1` in `U n`; a tree is
sent to the sequence of its depth-`k` truncations, which is injective on trees. The subset of the
sequences that are trees cannot be carved out, but it can be tagged:
`wcopy A B = Σs∈Π i∈ω. Pⁱ 1. (if s codes a tree then 1 else 0)` is in `U n`, in bijection with the
trees (`wenc`). It also gives `small (wset A B)` without any hypothesis.

**A model of W-types without `U_W`** (`Model/W_Model.thy`): `CIC_W` with the trees represented by their
copy, `wtype A B = wcopy A B`, nodes built by `wnode` (which encodes) and the recursor running on
the decoded trees. The types and the statements of the lemmas that `Port/CIC_W_Port.thy` uses are
those of `CIC_W`; `wmkV_app` and `wF_unfold` are stated with `wnode`.

## Status

`Port_Check/W_Port_Check.thy` is `Port/CIC_W_Port.thy` with only its imports changed, from
`CIC_Model.CIC_W` to `W_Model.W_Model`, and it goes through: the port of `WType`, `WType.mk`,
`WType.rec` and the recursor's equation (`inv_w`) holds on this model. `CIC_W`, and so `U_W`, is
not among its ancestors.

Not done yet: replacing `Model/CIC_W.thy` by `W_Model.thy` (with `W_From_Universes` moved into
`CIC_Base` or `CIC_Model`), dropping `U_W`, and updating the trusted base in the README (one axiom
fewer). Until then `CIC_W` and `U_W` stay as they are, and these sessions build beside them.

The sessions (ROOT): `W_Universes`, `W_Independence`, `W_Model`, `W_Port_Check`.

# W-types and the universe axioms

The universes `U n` of the model rest on the axioms of `Base/CIC_Sets.thy`: `U_trans`, `U_step`,
`U_omega`, `U_Pi` and `U_Sigma`. An earlier version also had `U_W`, which stated that the set of
well-founded trees of a W-type with labels and arities in `U n` is in `U n`. It is not needed,
and it does not follow from the others.

**A copy of the trees is in `U n`** (`Model/CIC_W_Copy.thy`, `W_copy`), from the five axioms only.
Iterating the functor `P X = Σa∈A. (B a → X)` ω times gives `Π i∈ω. Pⁱ 1` in `U n`; a tree is
sent to the sequence of its depth-`k` truncations, which is injective on trees. The subset of the
sequences that are trees cannot be carved out, but it can be tagged:
`wcopy A B = Σs∈Π i∈ω. Pⁱ 1. (if s codes a tree then 1 else 0)` is in `U n`, in bijection with the
trees (`wenc`). It also gives `small (wset A B)` without any hypothesis.

**The model of W-types is built on the copy** (`Model/CIC_W.thy`): `wtype A B = wcopy A B`, nodes
are built by `wnode` (which encodes) and the recursor runs on the decoded trees. The port of
`WType`, `WType.mk`, `WType.rec` and the recursor's equation (`Port/CIC_W_Port.thy`) is the same as
on the earlier model.

**The set of trees itself need not be in `U n`** (`Independence/W_Independence.thy`,
`U_W_not_derivable`). From a family of universes `K` that satisfies the five axioms and is also
closed under subsets (as the intended `V_κ` for inaccessibles `κ` are), it builds a family `M`
that satisfies the five but not `U_W`: the W-type of the natural numbers is not in `M 0`. The five
axioms build only full function spaces and full sums, never subsets, so the set of trees need not
be there. That no proof of `U_W` from the five exists then follows if such a `K` exists (ω
inaccessibles); this last step is argued, not formalized.

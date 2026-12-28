# Conventions

## Files

* `SectionNN/LemmaN_M.lean` holds Lemma N.M; `SectionNN/LemmaN_M/` holds its auxiliary files. The statement is sometimes in an auxiliary file
  (`Statement.lean`, `Final.lean`); `PAPER_MAP.md` gives the exact place.
* The other files of a section are named by their subject. In Section 8: `Modes/` (the mode construction), `Outputs/` (localized outputs), `Sides/`,
  `Pairs/` (terms with exactly two sides), `Core/` and `Leaves/` (one leaf, and the sum over the leaves).
* `Tools/` holds general facts used by a section.

## Names

* All declarations are in the namespace `TrilinearHilbert`; the later part of the development is in `TrilinearHilbert.Manuscript` and its subnamespaces.
* Results are named by their number: `lemma_4_12`, `prop_9_3`, `corollary_5_2`.
* Auxiliary results have descriptive names in snake case, definitions and types in camel case, as in Mathlib.

## The hypothesis

`LengSahSawhney` states: there is one constant `C` such that every 1-bounded `f` on an interval of length `L` with Gowers `U³` norm at least `δ` correlates
with a two-step nilsequence whose data are at most `quasiBound C δ`. It is a `def … : Prop` which the theorems take as an argument, not an axiom.

## Points where the code differs from the printed text

* Lemma 8.6: the printed sum uses `P N h ⊆ C N h`, which is given only for `i < N`. The last position has a separate argument.
* Lemma 4.8: the norm is `unorm μ f = |gowers8 μ f|^{1/8}`; `gowers8_nonneg` shows that the eighth power is a nonnegative real number.
* Lemma 6.3: the failure sets are assumed measurable.
* Lemma 6.4: the distance of tags is the graph distance truncated at a finite height.
* Lemma 4.3: the return lattice is constructed by repeated projection along a shortest vector, in place of Minkowski's theorem.
* Weighted estimates: the constant function in `WeightedFamilyBound` is not assumed to be monotone; `reg_wt` in `Classical/ApWeights.lean` supplies the
  uniformity which the extrapolation theorem needs.

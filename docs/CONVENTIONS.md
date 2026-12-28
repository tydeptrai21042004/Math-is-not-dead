# Conventions

## Files

* `SectionNN/LemmaN_M.lean` holds Lemma N.M with its auxiliary results. A name such as `Lemma3_1_and_3_3` holds both results; `PAPER_MAP.md` gives the exact place.
* A file consists of numbered parts, listed at its beginning. Each part starts with its own `/-! … -/` comment; a part which opens namespaces or declares
  variables is enclosed in `section … end`, so nothing of this kind passes to the next part.
* A result can have a second file, when another file of the library is needed between its two halves: `Lemma4_9_Chart`, `Lemma5_7_Scales`, `Proposition9_3_Cells`.
* The other files of a section are named by their subject. In Section 8: `Mode…` (the mode construction and its outputs), `Sides`, `PairBlocks` and `SidePairs`
  (terms with exactly two sides), `Leaf…` (one leaf, and the sum over the leaves).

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
* Weighted estimates: the constant function in `WeightedFamilyBound` is not assumed to be monotone; `reg_wt` in `Classical/MaximalTheorems.lean` supplies the
  uniformity which the extrapolation theorem needs.

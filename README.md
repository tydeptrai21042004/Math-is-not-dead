# The trilinear Hilbert transform in Lean 4

**Author:** Đặng Bá Ty

A Lean 4 / Mathlib formalization of the paper *An L³ bound for the trilinear Hilbert transform* (OpenAI).

```lean
theorem main_theorem (hLSS : LengSahSawhney) : TrilinearHilbertBound
```

The conclusion is Theorem 1.1 of the paper: the estimate `L³ × L³ × L³ → L¹` for Schwartz functions, and the unique bounded extension of the operator.

## Status

| | |
|---|---|
| Numbered results of the paper | each has a declaration, with a written proof for all except Theorem 4.7 |
| Hypothesis | **Theorem 4.7** (Leng–Sah–Sawhney, quantitative inverse theorem for the Gowers norm `U³`), as the proposition `LengSahSawhney` |
| `sorry`, `axiom` in the library | none (checked by text search) |
| Compiled | **no** — the sources have never been checked by Lean; errors have to be expected in the first build |

The two classical theorems cited in the proof of Lemma 7.1, the weighted maximal theorem and Rubio de Francia extrapolation, are proved in `Classical/`.

## Layout

```
TrilinearHilbert/        the formalization (561 files, about 180,000 lines)
  Main.lean              main_theorem
  Statement/             the operator and the statement of Theorem 1.1
  Section02/ … Section10/  one folder for each section of the paper
  Classical/             classical theorems cited by the paper
  Finite/                finite combinatorics and linear algebra
TrilinearHilbert.lean    imports the whole library
Audit.lean               prints the axioms of the main results
docs/                    paper map, build guide, conventions
scripts/audit.py         static checks, no Lean needed
```

A result of the paper is in the file with its number: Lemma 6.7 is in `Section06/Lemma6_7.lean`, with its auxiliary files in `Section06/Lemma6_7/`.

## Building

```
lake exe cache get
lake build                  # the library
lake build Audit            # axioms of the main results
python3 scripts/audit.py    # static checks
```

`docs/BUILDING.md` gives an order for the first build.

## Documentation

* [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md) — every numbered result with its declaration and file, and an index of all modules
* [`docs/BUILDING.md`](docs/BUILDING.md) — building, and how to work through the first errors
* [`docs/CONVENTIONS.md`](docs/CONVENTIONS.md) — names, namespaces, modelling choices

## Credits

The formalization is by **Đặng Bá Ty**; see `CITATION.cff`. The mathematics is that of the paper cited above; Theorem 4.7 is due to J. Leng, A. Sah and
M. Sawhney. The library is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

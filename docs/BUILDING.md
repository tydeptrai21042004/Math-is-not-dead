# Building

Requirements: `elan`; the toolchain is fixed in `lean-toolchain`, Mathlib in `lakefile.toml`.

```
lake exe cache get
lake build
```

## State

The sources have never been compiled. They were written against the source text of the pinned Mathlib, and checked by the scripts only. Errors have to be
expected: names, implicit arguments, unification, time limits. An error in one file hides all files which import it.

## An order for the first build

Build the targets one after the other, and correct the first error of each before going on. "New modules" is the number of files that the step adds.

| Step | Target | New modules | Total |
|---|---|---|---|
| 1 | `TrilinearHilbert.Compat` | 1 | 1 |
| 2 | `TrilinearHilbert.Statement.MainGoal` | 17 | 18 |
| 3 | `TrilinearHilbert.Section10.ActualAbsorptionBridge` | 39 | 57 |
| 4 | `TrilinearHilbert.Classical.Extrapolation` | 4 | 61 |
| 5 | `TrilinearHilbert.Section03.Lemma3_5` | 3 | 64 |
| 6 | `TrilinearHilbert.Section04.InverseTheorem` | 1 | 65 |
| 7 | `TrilinearHilbert.Section04.Lemma4_3` | 36 | 101 |
| 8 | `TrilinearHilbert.Section04.Lemma4_12.Statement` | 47 | 148 |
| 9 | `TrilinearHilbert.Section05.Lemma5_1.Statement` | 80 | 228 |
| 10 | `TrilinearHilbert.Section05.Proposition5_6.Levels` | 25 | 253 |
| 11 | `TrilinearHilbert.Section05.Proposition5_8.Tuple` | 14 | 267 |
| 12 | `TrilinearHilbert.Section06.Lemma6_7` | 14 | 281 |
| 13 | `TrilinearHilbert.Section06.Proposition6_8` | 11 | 292 |
| 14 | `TrilinearHilbert.Section06.Lemma6_9.Closed` | 5 | 297 |
| 15 | `TrilinearHilbert.Section10.GroupDecomposition` | 28 | 325 |
| 16 | `TrilinearHilbert.Section07.Lemma7_2` | 25 | 350 |
| 17 | `TrilinearHilbert.Section07.Proposition7_5` | 30 | 380 |
| 18 | `TrilinearHilbert.Section08.Lemma8_1` | 7 | 387 |
| 19 | `TrilinearHilbert.Section08.Proposition8_12` | 3 | 390 |
| 20 | `TrilinearHilbert.Section09.SparseCounting.KeyGeometry` | 52 | 442 |
| 21 | `TrilinearHilbert.Section09.Proposition9_3.Statement` | 17 | 459 |
| 22 | `TrilinearHilbert.Section08.Core.Estimates` | 24 | 483 |
| 23 | `TrilinearHilbert.Section08.Pairs.AllPatterns` | 49 | 532 |
| 24 | `TrilinearHilbert.Section08.Leaves.Attempt` | 13 | 545 |
| 25 | `TrilinearHilbert.Section10.Parameters.Choice` | 11 | 556 |
| 26 | `TrilinearHilbert.Main` | 1 | 557 |
| 27 | `TrilinearHilbert` | 4 | 561 |

Step 27 adds the four files which `main_theorem` does not use; they state Lemma 2.1, Theorem 2.2, Proposition 2.3, the remarks around Lemma 3.1 and
Lemma 4.2 for charts in several variables.

## After the build

`lake build Audit` prints the axioms of the main results. Only `propext`, `Classical.choice` and `Quot.sound` should occur. `LengSahSawhney` is a hypothesis and
does not occur in this list; it is visible in the statement of `main_theorem`.

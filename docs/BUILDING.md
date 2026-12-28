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

Build the files one after the other, for example `lake build TrilinearHilbert.Compat`, and correct the first error of each before going on. In this order every
file comes after the files which it imports.

| Step | Target `TrilinearHilbert.…` | Lines |
|---|---|---|
| 1 | `Section03.FiniteTools` | 1838 |
| 2 | `Section03.Lemma3_1_and_3_3` | 2276 |
| 3 | `Section07.Lemma7_1` | 1466 |
| 4 | `Classical.MaximalTheorems` | 1705 |
| 5 | `Compat` | 42 |
| 6 | `Section02.OuterStopping` | 109 |
| 7 | `Section10.ParameterOrder` | 406 |
| 8 | `Section05.Lemma5_3_Telescope` | 387 |
| 9 | `Section03.CompressionStages` | 1556 |
| 10 | `Section05.Summation` | 343 |
| 11 | `Section03.Lemma3_2` | 922 |
| 12 | `Section03.Lemma3_4` | 6159 |
| 13 | `Section04.Tools` | 1789 |
| 14 | `Section04.Lemma4_2` | 1435 |
| 15 | `Section08.Lemma8_2_and_8_4_to_8_6` | 1879 |
| 16 | `Statement.Theorem1_1` | 1746 |
| 17 | `Section02.OuterReduction` | 6018 |
| 18 | `Section04.CubeForms` | 3240 |
| 19 | `Section06.Lemma6_2_and_6_4` | 1740 |
| 20 | `Section04.Theorem4_7` | 1816 |
| 21 | `Section04.Charts` | 5097 |
| 22 | `Section04.Lemma4_8` | 2256 |
| 23 | `Section04.Lemma4_5` | 1614 |
| 24 | `Section03.Lemma3_5` | 1169 |
| 25 | `Section04.Lemma4_3` | 2473 |
| 26 | `Section04.Lemma4_4` | 1038 |
| 27 | `Section04.Lemma4_9_Chart` | 1600 |
| 28 | `Section04.Lemma4_11` | 2455 |
| 29 | `Section04.Lemma4_6` | 1808 |
| 30 | `Section04.Lemma4_10` | 942 |
| 31 | `Section04.Lemma4_9` | 1281 |
| 32 | `Section04.Lemma4_12` | 2859 |
| 33 | `Section05.Lemma5_4` | 1412 |
| 34 | `Section05.Lemma5_5` | 1526 |
| 35 | `Section10.BaseExpansion` | 575 |
| 36 | `Section05.Lemma5_1` | 6646 |
| 37 | `Section05.Lemma5_7_Scales` | 1781 |
| 38 | `Section05.Corollary5_2` | 1612 |
| 39 | `Section05.Lemma5_3` | 2642 |
| 40 | `Section05.Proposition5_6` | 6677 |
| 41 | `Section05.Lemma5_7` | 1440 |
| 42 | `Section05.Proposition5_8` | 2789 |
| 43 | `Section06.Lemma6_5` | 941 |
| 44 | `Section06.Lemma6_1` | 2629 |
| 45 | `Section06.Lemma6_6` | 2399 |
| 46 | `Section06.Lemma6_7` | 1739 |
| 47 | `Section06.Proposition6_8` | 3126 |
| 48 | `Section07.Lemma7_3` | 1706 |
| 49 | `Section08.Lemma8_7_and_8_8` | 1580 |
| 50 | `Section08.Proposition8_9` | 1332 |
| 51 | `Section08.Lemma8_1` | 1476 |
| 52 | `Section08.Lemma8_11_and_8_12` | 1305 |
| 53 | `Section09.Lemma9_1_Counting` | 5184 |
| 54 | `Section09.Lemma9_1` | 3465 |
| 55 | `Section09.Proposition9_3_GroupSums` | 752 |
| 56 | `Section09.Proposition9_2` | 3951 |
| 57 | `Section08.Lemma8_3` | 1664 |
| 58 | `Section09.Equation29` | 1382 |
| 59 | `Section09.Proposition9_3` | 1630 |
| 60 | `Section09.Equation33` | 3360 |
| 61 | `Section09.Proposition9_3_Cells` | 2461 |
| 62 | `Section08.ModeCounting` | 1958 |
| 63 | `Section06.Lemma6_9` | 2076 |
| 64 | `Section06.Lemma6_3` | 2640 |
| 65 | `Section06.SegmentLocalization` | 1565 |
| 66 | `Section07.Lemma7_4` | 1229 |
| 67 | `Section07.Lemma7_2` | 6666 |
| 68 | `Section07.SideStacks` | 1968 |
| 69 | `Section07.Proposition7_5` | 4073 |
| 70 | `Section02.Lemma2_1` | 621 |
| 71 | `Section10.ActiveEstimate` | 2708 |
| 72 | `Section07.Uses` | 4568 |
| 73 | `Section08.ModeExistence` | 2111 |
| 74 | `Section08.ModeOutputs` | 1555 |
| 75 | `Section08.Sides` | 2270 |
| 76 | `Section08.PairBlocks` | 1745 |
| 77 | `Section08.SidePairs` | 2408 |
| 78 | `Section08.LeafEstimate` | 1001 |
| 79 | `Section08.LeafUses` | 1279 |
| 80 | `Section08.LeafAttempt` | 940 |
| 81 | `Section10.Parameters` | 3839 |
| 82 | `Main` | 24 |
| 83 | `Section04.Lemma4_2_Multivariable` | 175 |

The files `Section04.Lemma4_2_Multivariable` are not imported by `Main`.

## After the build

`lake build Audit` prints the axioms of the main results. Only `propext`, `Classical.choice` and `Quot.sound` should occur. `LengSahSawhney` is a hypothesis and
does not occur in this list; it is visible in the statement of `main_theorem`.

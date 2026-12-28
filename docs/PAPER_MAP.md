# From the paper to the code

Paper: OpenAI, *An L³ bound for the trilinear Hilbert transform*.

None of the proofs has been compiled yet; see `BUILDING.md`.

## Numbered results

| Paper | Lean declaration | File in `TrilinearHilbert/` |
|---|---|---|
| Theorem 1.1 | `main_theorem` | `Main.lean` |
| Lemma 2.1 | `lemma_2_1` (the proof of the theorem uses only the cases `local_q_bound`, `HI_two_L1`) | `Section02/Lemma2_1.lean`, `Section02/LocalQ.lean`, `Section04/Lemma4_11/LocalForm.lean` |
| Theorem 2.2 | `theorem_2_2` | `Section10/UniformEstimate.lean` |
| Proposition 2.3 | `proposition_2_3` | `Section10/UniformEstimate.lean` |
| Lemma 2.4 (reduction of Theorem 1.1) | `outer_uniform_of_normalized`, `full_main_of_normalized`, `main_of_base_expansion` | `Section02/OuterAbsorption.lean`, `Section02/OuterConcreteWindow.lean`, `Section10/ActualAbsorptionBridge.lean` |
| Lemma 3.1 | `lemma_3_1`; the remarks around it: `spatial_packing`, `union_fraction` | `Section03/Lemma3_1/Packing.lean`, `Section03/Lemma3_1/Attempts.lean` |
| Lemma 3.2 | `lemma_3_2` | `Section03/Lemma3_2/Assembly.lean` |
| Lemma 3.3 | `lemma_3_3` | `Section03/Lemma3_3/Assembly.lean` |
| Lemma 3.4 | `lemma_3_4` | `Section03/LocalBirthBridge.lean` |
| Lemma 3.5 | `height_bins_count`, `scales_count`, `scale_sum`; suprema and Euclidean norms: `sup_mem_evals`, `euclid_bins`, `euclid_scales`, `euclid_sum` | `Section03/Lemma3_5.lean`, `Section03/Lemma3_5/Scales.lean`, `Section03/Lemma3_5/Extras.lean` |
| Definition 4.1 | `Atom`, `Cx` | `Section04/Lemma4_2.lean`, `Section04/Gevrey.lean` |
| Lemma 4.2 | `Cx.conj`, `Cx.mul`, `Cx.scale`, `translate_exists`; several variables: `lemma_4_2_multivariable` | `Section04/Lemma4_2.lean`, `Section04/Gevrey.lean`, `Section04/Lemma4_2/Multivariable.lean` |
| Lemma 4.3 | `lemma_4_3` | `Section04/Lemma4_3.lean` |
| Lemma 4.4 | `lemma_4_4` | `Section04/Lemma4_4.lean` |
| Lemma 4.5 | `lemma_4_5` | `Section04/Lemma4_5/Pair.lean` |
| Lemma 4.6 | `lemma_4_6_first`, `lemma_4_6_second` | `Section04/Lemma4_6.lean`, `Section04/Lemma4_6/Second.lean` |
| **Theorem 4.7** (hypothesis) | `LengSahSawhney` | `Section04/InverseTheorem.lean` |
| Lemma 4.8 | `cube_L2_circle`, `unorm_add_L2`, `unorm_ext16_le` | `Section04/Lemma4_8.lean`, `Section04/Lemma4_8/L2.lean`, `Section04/Lemma4_8/Interval.lean` |
| Lemma 4.9 | `lemma_4_9` | `Section04/Lemma4_9.lean` |
| Lemma 4.10 | `lemma_4_10` | `Section04/Lemma4_9.lean` |
| Lemma 4.11 | `lemma_4_11_first`, `HI_two_L1` | `Section04/Lemma4_11/KernelSeries.lean`, `Section04/Lemma4_11/LocalForm.lean` |
| Lemma 4.12 | `lemma_4_12` | `Section04/Lemma4_12/Statement.lean` |
| Lemma 5.1 | `lemma_5_1` | `Section05/Lemma5_1/Statement.lean` |
| Corollary 5.2 | `corollary_5_2` | `Section05/Corollary5_2.lean` |
| Lemma 5.3 | `estimate_7`, `replace_two` | `Section05/Lemma5_3.lean`, `Section05/Lemma5_3/Both.lean` |
| Lemma 5.4 | `lemma_5_4` | `Section05/Lemma5_4.lean` |
| Lemma 5.5 | `lemma_5_5_tuple`, `lemma_5_5_limit` | `Section05/Lemma5_5/Limit.lean` |
| Proposition 5.6 | `prop_5_6`, `prop_5_6_tuple` | `Section05/Proposition5_6.lean`, `Section05/Proposition5_6/Levels.lean` |
| Lemma 5.7 | `lemma_5_7_count`, `lemma_5_7_sum` | `Section05/Lemma5_7.lean` |
| Proposition 5.8 | `prop_5_8_tuple` | `Section05/Proposition5_8/Tuple.lean` |
| Lemma 6.1 | `lemma_6_1` | `Section06/Lemma6_1.lean` |
| Lemma 6.2 | `path_endpoints` | `Section06/Lemma6_2.lean` |
| Lemma 6.3 | `data_changes`, `colour_antitone`, `colour_lt`, `exceptional_roots` | `Section06/Lemma6_3/ColourBudget.lean`, `Section06/Lemma6_3/Probabilistic.lean` |
| Lemma 6.4 | `mask_inclusion`, `mask_neighbor_closure`, `mask_short_path`, `mask_separation` | `Section06/Lemma6_4.lean` |
| Lemma 6.5 | `lemma_6_5` | `Section06/Lemma6_5.lean` |
| Lemma 6.6 | `lemma_6_6` | `Section06/Lemma6_6.lean` |
| Lemma 6.7 | `lemma_6_7` | `Section06/Lemma6_7.lean` |
| Proposition 6.8 | `proposition_6_8` | `Section06/Proposition6_8.lean` |
| Lemma 6.9 | `lemma_6_9_closed` | `Section06/Lemma6_9/Closed.lean` |
| Lemma 7.1 | `lemma_7_1` | `Section07/Lemma7_1.lean` |
| Lemma 7.2 | `lemma_7_2` | `Section07/Lemma7_2.lean` |
| Lemma 7.3 | `lemma_7_3`, `lemma_7_3_shared` | `Section07/Lemma7_3.lean` |
| Lemma 7.4 | `lemma_7_4` | `Section07/Lemma7_4.lean` |
| Proposition 7.5 | `prop_7_5` | `Section07/Proposition7_5.lean` |
| Lemma 8.1 | `lemma_8_1` | `Section08/Lemma8_1.lean` |
| Lemma 8.2 | `exceptional_blocks`, `tiny_of_mem` | `Section08/Lemma8_2.lean` |
| Lemma 8.3 | `height_stabilization` | `Section08/Lemma8_3/Final.lean` |
| Lemma 8.4 | `coherence`, `core_const`, `core_coherence`, `core_upper_density` | `Section08/Lemma8_4_and_8_10.lean` |
| Lemma 8.5 | `entry_rank_summation`, `harmonic_le_one_add_log` | `Section08/Lemma8_5_and_8_6.lean` |
| Lemma 8.6 | `bad_density_chains` | `Section08/Lemma8_5_and_8_6.lean` |
| Lemma 8.7 | `lemma_8_7` | `Section08/Lemma8_7.lean` |
| Lemma 8.8 | `lemma_8_8` | `Section08/Lemma8_8.lean` |
| Proposition 8.9 | `prop_8_9` | `Section08/Proposition8_9.lean` |
| Lemma 8.10 | `rep_mem`, `rep_hereditary`, `rep_nonadjacent`, `rep_separated` | `Section08/Lemma8_4_and_8_10.lean` |
| Lemma 8.11 | `lemma_8_11` | `Section08/Lemma8_11.lean` |
| Proposition 8.12 | `prop_8_12` | `Section08/Proposition8_12.lean` |
| Lemma 9.1 | `lemma_9_1` | `Section09/SparseCounting/KeyGeometry.lean` |
| Proposition 9.2 | `prop_9_2` | `Section09/Proposition9_2/Statement.lean` |
| Proposition 9.3 | `prop_9_3` | `Section09/Proposition9_3/Statement.lean` |
| Section 10.2 (retained cells) | `retained_bound` | `Section10/Parameters/Choice.lean` |
| Section 10.3 (parameters) | `num_goal` | `Section10/Parameters/Choice.lean` |
| Section 10.4 (base expansion) | `remaining_of_active`, `expansion_of_active` | `Section10/ActiveEstimate.lean` |
| Weighted maximal theorem (cited in 7.1) | `scalar_input` | `Classical/WeightedMaximalTheorem.lean` |
| Rubio de Francia extrapolation (cited in 7.1) | `rdf_input` | `Classical/Extrapolation.lean` |

Theorem 2.2 and Proposition 2.3 have the same hypothesis `LengSahSawhney` as Theorem 1.1. Four files are not used by `main_theorem`; they are here so that
every numbered statement of the paper has its own declaration: `Section02/Lemma2_1.lean`, `Section03/Lemma3_1/Attempts.lean`,
`Section04/Lemma4_2/Multivariable.lean`, `Section10/UniformEstimate.lean`.

# Module index

## `Statement/` — The operator and the statement of Theorem 1.1

| File | Content |
|---|---|
| `BoundedTrilinearExtension.lean` | Bounded trilinear extension |
| `ExtensionBridge.lean` | Extension bridge |
| `GlobalLipschitzCancellation.lean` | The O(\|t\|) hypothesis follows from global Lipschitz control |
| `LocalForms.lean` | §2 — definition of the four-linear local form |
| `LocalTargets.lean` | Section 2: grid cells, admissible kernels and local forms |
| `MainGoal.lean` | Main goal |
| `PairedKernelBound.lean` | Uniform control of the symmetrized kernel near t = 0 |
| `PrincipalValue.lean` | Principal value |
| `PrincipalValueGoals.lean` | The sign convention of the truncated operator |
| `SchwartzOperator.lean` | Schwartz operator |
| `SchwartzPrincipalValue.lean` | Schwartz principal value |
| `SchwartzSizeBridge.lean` | Exact Schwartz -> uniform size bridge |
| `SchwartzSpatialL1.lean` | Schwartz spatial `L1` |
| `SignConvention.lean` | §1–2: pointwise sign convention for t ↦ -t |
| `SymmetricKernel.lean` | Algebraic symmetrization of the integrand in |
| `SymmetricLocalCancellation.lean` | Independent quantitative cancellation at the singularity |
| `SymmetricNumerator.lean` | Independent local cancellation for the trilinear Hilbert transform |
| `TrilinearHilbertTransform.lean` | Theorem 1.1 |
| `TruncationSign.lean` | Truncation sign |

## `Section02/` — The outer reduction

| File | Content |
|---|---|
| `CellMeasure.lean` | Measurability of grid cells |
| `DepthBound.lean` | The local estimate at a finite depth |
| `DepthGeometry.lean` | Local norms and the maximal function |
| `LeastBound.lean` | The least constant in the local estimate |
| `Lemma2_1.lean` | Lemma 2.1 of the paper (p. 4): the local absolute estimate |
| `LocalForm.lean` | The local form and its absolute bound |
| `LocalL2.lean` | The local form on `L²` inputs |
| `LocalQ.lean` | The local estimate with equal exponents |
| `MainReduction.lean` | Reduction of Theorem 1.1 to compactly supported inputs |
| `OuterAbsorption.lean` | Lemma 2.4 (p. 5): the absorption argument |
| `OuterConcreteWindow.lean` | Outer concrete window |
| `OuterGeometry.lean` | Lemma 2.4: nested intervals and first stops |
| `OuterKernel.lean` | Outer kernel |
| `OuterKernelCells.lean` | Outer kernel cells |
| `OuterLattices.lean` | Outer lattices |
| `OuterNormalization.lean` | Outer normalization |
| `OuterPartition.lean` | Outer partition |
| `OuterRecursion.lean` | Outer recursion |
| `OuterRescaledCancellation.lean` | Outer rescaled cancellation |
| `OuterScaleLimit.lean` | Outer scale limit |
| `OuterSmoothCutoffs.lean` | Outer smooth cutoffs |
| `OuterSparse.lean` | Outer sparse |
| `PairIntegral.lean` | Pair integral |
| `StoppingPacking.lean` | Stopping packing |
| `Tools/OuterStopping.lean` | §2: four-family stopping loss and abstract absorption |
| `Tools/UniformBootstrap.lean` | Uniform abstract absorption (Section 2) |

## `Section03/` — Packing, projections, compression, height bins

| File | Content |
|---|---|
| `AccuracyTail.lean` | Accuracy tail |
| `AttemptTreePacking.lean` | Attempt tree packing |
| `BirthSupportedColumns.lean` | Birth supported columns |
| `CompressionAssembly.lean` | Compression assembly |
| `CompressionColumnEnergy.lean` | Compression column energy |
| `CompressionEnergySplit.lean` | Compression energy split |
| `CompressionMaximal.lean` | Compression maximal |
| `CompressionMeasureBridge.lean` | Compression measure bridge |
| `CompressionMoments.lean` | Compression moments |
| `CompressionRefit.lean` | Compression refit |
| `CompressionVectorRows.lean` | Lemma 3.4 (pp. 12–13): the coefficient errors of vector rows |
| `CutRefit.lean` | Cut refit |
| `ErrorRows.lean` | Error rows |
| `FourthMoment.lean` | Fourth moment |
| `HeightPacketCover.lean` | Lemma 3.5: covers by packets |
| `HilbertLogBound.lean` | Hilbert log bound |
| `IntegratedRows.lean` | Integrated rows |
| `L2MomentAssembly.lean` | `L2` moment assembly |
| `L2Projection.lean` | `L2` projection |
| `Lemma3_1/Attempts.lean` | Section 3.1 (pp. 6-7): spatial packing, and the remark after Lemma 3.1 |
| `Lemma3_1/Packing.lean` | Lemma 3.1: packing |
| `Lemma3_2/Assembly.lean` | Lemma 3.2: assembly |
| `Lemma3_3/Assembly.lean` | Lemma 3.3: assembly |
| `Lemma3_3/Statement.lean` | Lemma 3.3: statement |
| `Lemma3_3/Submodules.lean` | Lemma 3.3: submodules |
| `Lemma3_5.lean` | Lemma 3.5 (1) of the manuscript (p. 13): height bins |
| `Lemma3_5/Extras.lean` | Lemma 3.5 of the manuscript (p. 13): explicit constant and the two additions |
| `Lemma3_5/Scales.lean` | Lemma 3.5 (2) and (3) of the manuscript (p. 13) |
| `LocalBirthBridge.lean` | Local birth bridge |
| `MeasuredMaximal.lean` | Measured maximal |
| `PrivateColumns.lean` | Lemma 3.2: columns with private coordinates |
| `PrivateRefit.lean` | Private refit |
| `RefiningCuts.lean` | Refining cuts |
| `ScalarMoment.lean` | Scalar moment |
| `SeparatedRows.lean` | Separated rows |
| `StageProjectionBridge.lean` | Stage projection bridge |
| `StageRefit.lean` | Stage refit |
| `StoppingBudget.lean` | Stopping budget |
| `StoppingConstruction.lean` | Lemma 3.4: the stopping rule for the averages |
| `StoppingEnergy.lean` | Stopping energy |
| `StoppingPartition.lean` | Stopping partition |
| `Tools/CompressionRowError.lean` | Lemma 3.4: finite row error after coefficient stopping |
| `Tools/GeneralNestedProjectionEnergy.lean` | Lemma 3.3: square variation of a single nested projection family |
| `Tools/GenericDyadicGroups.lean` | Generic dyadic groups |
| `Tools/HilbertPrefixEnergy.lean` | Hilbert prefix energy |
| `Tools/NormedDyadicPrefix.lean` | Normed dyadic prefix |
| `Tools/NormedPrefixProducts.lean` | Normed prefix products |
| `Tools/Packing.lean` | Lemma 3.1: scalar finite-generation packing |
| `Tools/PathLabelEnergy.lean` | Lemma 3.4: exact finite path-label energy budget |
| `Tools/PrefixCombinatorics.lean` | Independent finite prefix combinatorics (preparation for Lemma 3.3) |
| `Tools/PrivateCoordinates.lean` | §3.2: elementary private-coordinate algebra |
| `Tools/PrivateEnergyExact.lean` | Lemma 3.2: pointwise private-coordinate Gram lower estimate |

## `Section04/` — Quadratic charts and local detection

| File | Content |
|---|---|
| `Charts/ActualShortReturns.lean` | Actual short returns |
| `Charts/ChartTranslation.lean` | Chart translation |
| `Charts/ExactPhaseSplitting.lean` | Exact phase splitting |
| `Charts/InverseTransfer.lean` | Inverse transfer |
| `Charts/LatticeSupport.lean` | Lattice support |
| `Charts/PolarProjector.lean` | Lemma 4.3 (p. 18): integer dual vectors and the slow projector |
| `Charts/ReturnCovariance.lean` | Return covariance |
| `Charts/ReturnThreshold.lean` | Return threshold |
| `Charts/UniformInverseContract.lean` | The interface of the inverse theorem with uniform constants |
| `CramerRule.lean` | Quantitative Cramer rule for vectors of bounded height |
| `Gevrey.lean` | Gevrey bounds and the quantitative half of Lemma 4.2 (pp. 15–16) |
| `Identities.lean` | Algebraic identities of Sections 4 and 6 |
| `InverseTheorem.lean` | Theorem 4.7 (Leng-Sah-Sawhney), the one external hypothesis |
| `Lemma4_10.lean` | Lemma 4.10 of the manuscript (p. 26): the structured, uniform and `L¹` decomposition |
| `Lemma4_10/Atoms.lean` | Lemma 4.10 for chart atoms |
| `Lemma4_10/Duality.lean` | Lemma 4.10 (p. 26): the `L¹`-duality bound `‖h‖_∞ ≤ σ⁻¹` |
| `Lemma4_10/Interval.lean` | Lemma 4.10 on an interval (p. 26) |
| `Lemma4_10/L2.lean` | Lemma 4.10 on `L²` (p. 26) |
| `Lemma4_11.lean` | Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate |
| `Lemma4_11/KernelSeries.lean` | Lemma 4.11: the Fourier series of the kernel (p. 27) |
| `Lemma4_11/Local.lean` | Lemma 4.11, first bound, for the local form `H_I` (p. 27) |
| `Lemma4_11/LocalForm.lean` | The local form `H_I` (p. 4); Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)`; Lemma 4.11, second bound |
| `Lemma4_11/Reduction.lean` | Lemma 4.11, first bound: from slots and Fourier modes to the circle averages |
| `Lemma4_11/Series.lean` | Lemma 4.11, first bound: absolutely convergent kernels and `L²` inputs (p. 27) |
| `Lemma4_12.lean` | Lemma 4.12 (pp. 27–29): the chain of tolerances, and quasipolynomial budgets |
| `Lemma4_12/BoundedInputs.lean` | Lemma 4.12 (local detection) for bounded inputs, from Theorem 4.7 |
| `Lemma4_12/Form.lean` | Lemma 4.12: the normalized four-linear form and its absolute estimates |
| `Lemma4_12/Pair.lean` | Lemma 4.12: an atom pair with a large form gives a moment (p. 28) |
| `Lemma4_12/Separation.lean` | Lemma 4.12: Lemma 4.5 with the high shells discarded (p. 28) |
| `Lemma4_12/Statement.lean` | Lemma 4.12 (local detection), pp. 27–29, from Theorem 4.7 |
| `Lemma4_12/Term.lean` | Lemma 4.12: one separated term with a large form gives a moment (pp. 28–29) |
| `Lemma4_2.lean` | Definition 4.1 and Lemma 4.2 of the manuscript (pp. 15-16) |
| `Lemma4_2/Multivariable.lean` | Lemma 4.2 for charts in several variables (p. 15) |
| `Lemma4_3.lean` | Lemma 4.3 (scale-wise Weyl alternative): the statement of the paper (p. 16) |
| `Lemma4_3/Fourier.lean` | Lemma 4.3 (scale-wise Weyl alternative), pp. 16–18 |
| `Lemma4_3/Lattice.lean` | Lemma 4.3: the geometry of numbers (pp. 17–18) |
| `Lemma4_3/Split.lean` | Lemma 4.3: from the return bound to the splitting (2) (pp. 17–18) |
| `Lemma4_4.lean` | Lemma 4.4 (chart expansion) for the splitting of Lemma 4.3 (pp. 18–20) |
| `Lemma4_5.lean` | Lemma 4.5 (progression separation), one atom at a time (pp. 20–21) |
| `Lemma4_5/Pair.lean` | Lemma 4.5 (progression separation) for a pair of atoms (pp. 20–21) |
| `Lemma4_6.lean` | Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r` |
| `Lemma4_6/Second.lean` | Lemma 4.6, second assertion (pp. 21–22) |
| `Lemma4_8.lean` | Lemma 4.8 of the manuscript (p. 22): the mixed cube form and its `L²` bound |
| `Lemma4_8/Interval.lean` | Lemma 4.8, last clause (p. 22): `‖g‖_U ≤ C ‖g‖_{2,[0,1)}` for supported functions |
| `Lemma4_8/L2.lean` | Lemma 4.8 on all of `L²`: continuity, a.e. invariance, seminorm |
| `Lemma4_8/Seminorm.lean` | Lemma 4.8 of the manuscript (pp. 22–23): the cube Cauchy–Schwarz inequality |
| `Lemma4_8/Triangle.lean` | Lemma 4.8 of the manuscript (p. 23): `‖·‖_U` is a seminorm |
| `Lemma4_9.lean` | Lemma 4.9 (continuous bounded inverse theorem, pp. 23–26) from Theorem 4.7 |
| `Lemma4_9/Enlarge.lean` | Lemma 4.9 (pp. 25–26): the interpolating function is a chart atom of bounded complexity |
| `Lemma4_9/Floor.lean` | Lemma 4.9, last step (p. 25): the exact floor interpolation |
| `Lemma4_9/Mesh.lean` | Lemma 4.9 (p. 23): from the circle norm to the norm of Theorem 4.7 |
| `Lemma4_9/Nilsequence.lean` | Lemma 4.9 (pp. 24–25): the nilsequence of Theorem 4.7 as a sum of sampled chart atoms |
| `Lemma4_9/ReducedSample.lean` | Lemma 4.9 (pp. 24–25): a sampled chart with bounded parameters |
| `Lemma4_9/Telescope.lean` | Lemma 4.9, first step (p. 23): the eight-factor telescoping bound in `L¹` |
| `QuadraticPhase.lean` | Quadratic phases on a bounded box, and Fourier series with explicit truncation |
| `RationalProjection.lean` | Orthogonal projections onto rational subspaces, with heights |
| `Tools/ChartPhase.lean` | Chart phase |
| `Tools/CramerNumerators.lean` | Cramer numerators |
| `Tools/Cube/BoundedApproximation.lean` | Lemma 4.9: approximation by bounded continuous functions |
| `Tools/Cube/ChangesOfVariables.lean` | Changes of variables |
| `Tools/Cube/DensityTransfer.lean` | Lemma 4.9: from continuous functions to bounded functions |
| `Tools/Cube/Energy.lean` | Energy |
| `Tools/Cube/Interval.lean` | Interval |
| `Tools/Cube/MeshLimit.lean` | Mesh limit |
| `Tools/DetectionExtraction.lean` | Detection extraction |
| `Tools/EvaluationDominance.lean` | Lemma 3.5: integer relations and dominant evaluations |
| `Tools/HeightBoundedRelation.lean` | Height bounded relation |
| `Tools/Inverse/Derivative.lean` | Derivative |
| `Tools/Inverse/DiscreteDomain.lean` | Theorem 4.7: the discrete `U³` norm on an interval |
| `Tools/Inverse/ExternalInterface.lean` | The interface of the inverse theorem |
| `Tools/Inverse/Extremal.lean` | Extremal |
| `Tools/Inverse/FloorTransfer.lean` | Floor transfer |
| `Tools/Inverse/MeshInput.lean` | Mesh input |
| `Tools/Inverse/TwoStepCoordinates.lean` | Two step coordinates |
| `Tools/Inverse/TwoStepLattice.lean` | Two step lattice |
| `Tools/Inverse/UniformNormalization.lean` | Uniform normalization |
| `Tools/L1Duality.lean` | `L1` duality |
| `Tools/OscillatoryIntegral.lean` | Oscillatory integral |
| `Tools/OscillatoryPreGraph.lean` | Oscillatory pre graph |
| `Tools/ProgressionSeparationAlgebra.lean` | Progression separation algebra |
| `Tools/RationalCramerBridge.lean` | Rational Cramer bridge |
| `Tools/RationalHeightBounds.lean` | Rational height bounds |
| `Tools/ShortBlockResonance.lean` | Short block resonance |
| `Tools/Weyl/BallPacking.lean` | Ball packing |
| `Tools/Weyl/Integral.lean` | Integral |
| `Tools/Weyl/IteratedSamples.lean` | Lemma 4.3: iterated translations |
| `Tools/Weyl/ReturnAlgebra.lean` | Lemma 4.3: algebra of the returns |
| `Tools/Weyl/Returns.lean` | Returns |
| `Tools/Weyl/Subspace.lean` | Subspace |

## `Section05/` — The adaptive expansion

| File | Content |
|---|---|
| `AccuracySummation.lean` | Accuracy summation |
| `BaseSummation.lean` | Base summation |
| `ChronologicalExpansion.lean` | Chronological expansion |
| `ComplexPredictorMoment.lean` | Complex predictor moment |
| `ConcreteRestrictions.lean` | Concrete restrictions |
| `Corollary5_2.lean` | Corollary 5.2 (pp. 31-32): a finite predictor list |
| `Corollary5_2/Atom.lean` | Corollary 5.2 (pp. 31-32), one term: all Fourier bands together |
| `Corollary5_2/Series.lean` | Corollary 5.2 (pp. 31-32): fixed multipliers, and a series of separated terms |
| `Lemma5_1/Admissible.lean` | Lemma 5.1 (pp. 29-31): admissible sequences of inputs |
| `Lemma5_1/Atom.lean` | Lemma 5.1 (p. 30): the finite catalog of an atom at one scale |
| `Lemma5_1/Bump.lean` | Lemma 5.1 (p. 31): the mean-zero bumps |
| `Lemma5_1/Catalog.lean` | Lemma 5.1 (pp. 30-31): the scale sum for a finite catalog |
| `Lemma5_1/Clumps.lean` | Lemma 5.1 (pp. 30–31): exceptional scales and clumps of centers |
| `Lemma5_1/Coefficients.lean` | Lemma 5.1 (p. 31): the combined coefficient of a clump |
| `Lemma5_1/Coordinates.lean` | Lemma 5.1 (p. 31): the kernel in the coordinates `(y_i, y_j)` |
| `Lemma5_1/Depth.lean` | Lemma 5.1 (pp. 30-31): absolute bounds at each depth, the tail, and the assembly |
| `Lemma5_1/Linear.lean` | Lemma 5.1 (p. 31): the scale sum for the linear clumps |
| `Lemma5_1/Multiplicity.lean` | Lemma 5.1 (p. 31): the frequency multiplicity of the retained rows |
| `Lemma5_1/Native.lean` | Lemma 5.1: from the project's kernels and forms to the two-coordinate form |
| `Lemma5_1/Projection.lean` | Lemma 5.1 (pp. 29-31): projection sequences are admissible |
| `Lemma5_1/Rows.lean` | Lemma 5.1 (p. 31): the square-function estimate |
| `Lemma5_1/SingleScale.lean` | Lemma 5.1 (p. 30): the single-scale bound and the change of cutoff |
| `Lemma5_1/Statement.lean` | Lemma 5.1 (p. 30): a scale sum for one separated term |
| `Lemma5_1/Tensor.lean` | Lemma 5.1 (p. 31): the kernel as a sum of tensor products of mean-zero bumps |
| `Lemma5_3.lean` | Lemma 5.3 (pp. 32-33): delayed predictor replacement, estimate (7) |
| `Lemma5_3/Both.lean` | Lemma 5.3 (p. 32): replacement in both positions |
| `Lemma5_3/Columns.lean` | Lemma 5.3 (p. 32): the concrete column spaces |
| `Lemma5_3/Grid.lean` | Lemma 5.3 (pp. 32-33): conditional expectations on a dyadic grid, and one error row |
| `Lemma5_3/QuadraticKernel.lean` | Lemma 5.3 (p. 33): the part of the kernel with a quadratic phase |
| `Lemma5_3/Telescope.lean` | Lemma 5.3 (pp. 32–33): the telescoping representation and the sum over scales |
| `Lemma5_4.lean` | Lemma 5.4 (inherited adaptive approximation), pp. 33–34, from Theorem 4.7 |
| `Lemma5_4/Cells.lean` | Lemma 5.4: fits on the cells of a dyadic tree |
| `Lemma5_4/Ridge.lean` | Section 3.2 and Lemma 5.4: fits with private coordinates |
| `Lemma5_4/Tree.lean` | Lemma 5.4, the stopping construction on a dyadic tree |
| `Lemma5_5.lean` | Lemma 5.5, the pair estimates (pp. 34–35) |
| `Lemma5_5/Limit.lean` | Lemma 5.5 (pp. 34–35): the form is the limit of the tuple sums |
| `Lemma5_7.lean` | Lemma 5.7 (pp. 37–38): few active scales for a fixed triple |
| `Lemma5_7/Bands.lean` | Lemma 5.7 (p. 38), last step, and Proposition 5.8 (p. 38): dyadic bands and minima |
| `Lemma5_7/Count.lean` | Lemma 5.7 (pp. 37–38): the number of active scales of a chart |
| `Lemma5_7/Expand.lean` | Lemma 5.7 (p. 37): the chart expansion, uniformly in the horizontal position |
| `Lemma5_7/Form.lean` | Lemma 5.7 (p. 37): the transposed norm bounds the form |
| `Lemma5_7/Gap.lean` | Lemma 5.7 (pp. 37–38): one gap scale |
| `Lemma5_7/Product.lean` | Lemma 5.7 (p. 37): products of chart atoms in several variables |
| `Lemma5_7/Scales.lean` | Lemma 5.7 (pp. 37–38): the gap scales and the marginal cancellation |
| `PairComparison.lean` | Pair comparison |
| `Proposition5_6.lean` | Proposition 5.6 (pp. 35–36): truncating the two high positions |
| `Proposition5_6/Atoms.lean` | Atom complexity of the predictor columns (pp. 32, 35, 38) |
| `Proposition5_6/Births.lean` | Proposition 5.6 (p. 35): the sum over pair-birth roots |
| `Proposition5_6/Bridge.lean` | Proposition 5.6: list fits are the projections of the column spaces |
| `Proposition5_6/Count.lean` | Proposition 5.6 (p. 35): the number of predictors |
| `Proposition5_6/Fits.lean` | Proposition 5.6 (pp. 35–36): the delayed high fits |
| `Proposition5_6/Labels.lean` | Proposition 5.6: from inherited lists on words to families of labelled columns |
| `Proposition5_6/Levels.lean` | Proposition 5.6 for the tuples of Lemma 5.5 (pp. 33–37) |
| `Proposition5_6/Lists.lean` | Proposition 5.6 (pp. 35–36): the lists of columns |
| `Proposition5_6/Local.lean` | Proposition 5.6 (p. 35): one pair of low atoms, for trees of lists |
| `Proposition5_6/Low.lean` | Proposition 5.6 (p. 35): one pair of low labels |
| `Proposition5_6/Old.lean` | Proposition 5.6: the older families |
| `Proposition5_6/Pair.lean` | Proposition 5.6 (p. 35): one pair of low columns, with the parameters chosen |
| `Proposition5_6/Pairs.lean` | Proposition 5.6 (pp. 35–36): the pair estimates for the arguments (9) |
| `Proposition5_6/Params.lean` | Proposition 5.6 (p. 35): the choice of the parameters |
| `Proposition5_6/Segment.lean` | Proposition 5.6 (p. 35): the error on one segment |
| `Proposition5_6/Sum.lean` | Proposition 5.6 (p. 35): the sum over all pairs of low labels |
| `Proposition5_8.lean` | Proposition 5.8 (p. 38): reduction to the active cell minimum |
| `Proposition5_8/Energy.lean` | Section 5.5 (p. 37): the rolling square estimate |
| `Proposition5_8/Expand.lean` | Proposition 5.8 (p. 38): expansion into triples of scalar columns |
| `Proposition5_8/Join.lean` | Proposition 5.8 (p. 38) on a segment, with the arguments of Proposition 5.6 |
| `Proposition5_8/Lead.lean` | The leading update levels, and sums over segments (pp. 37–39) |
| `Proposition5_8/Paths.lean` | Lemma 5.7, last assertion, and Proposition 5.8 (p. 38): from the path count to the active collection |
| `Proposition5_8/Tuple.lean` | Proposition 5.8 (p. 38) for the tuples of Proposition 5.6 |
| `ScaleKernel.lean` | Scale kernel |
| `TinyGapClosure.lean` | Tiny gap closure |

## `Section06/` — Tags, masks, catalogues and localization

| File | Content |
|---|---|
| `BaseColumns.lean` | Base columns as vertices of the tag graph |
| `Lemma6_1.lean` | Lemma 6.1 (Separation of different tags), p. 40 |
| `Lemma6_1/Coordinates.lean` | Lemma 6.1 (p. 40): the four-linear form in the coordinates of the two spectators |
| `Lemma6_1/Cross.lean` | Lemma 6.1 (pp. 40–41), second assertion: columns of different tags in distinct slots |
| `Lemma6_1/Return.lean` | Lemma 6.1 (pp. 40–41): many returns against two square-integrable spectators |
| `Lemma6_1/Same.lean` | Lemma 6.1 (p. 40), first assertion: same-slot columns of different tags |
| `Lemma6_1/Split.lean` | Lemma 6.1 (p. 40), algebraic part: from bounded returns to an edge of the tag graph |
| `Lemma6_2.lean` | Lemma 6.2 of the manuscript (p. 41): endpoint bounds along a short path |
| `Lemma6_3/ColourBudget.lean` | Lemma 6.3 of the manuscript, deterministic part (pp. 41-43): the colour budget |
| `Lemma6_3/Local.lean` | Lemma 6.3 (pp. 41-43): the construction only sees the past |
| `Lemma6_3/Probabilistic.lean` | Lemma 6.3 of the manuscript, probabilistic part (p. 43) |
| `Lemma6_4.lean` | Lemma 6.4 of the manuscript (pp. 42-45): mask inclusion, closure, separation |
| `Lemma6_5.lean` | Lemma 6.5 (p. 45): Bessel separation of usable endpoint spaces |
| `Lemma6_6.lean` | Lemma 6.6 (A uniform same-tag test), pp. 46–47 |
| `Lemma6_6/Lift.lean` | Lemma 6.6 (pp. 46–47): a pure column as a series of products of same-tag templates |
| `Lemma6_6/Test.lean` | Lemma 6.6 (p. 47): the bound for one separated term |
| `Lemma6_7.lean` | Lemma 6.7 (Catalog closure and its budget), pp. 47–49 |
| `Lemma6_7/Budget.lean` | Lemma 6.7 (p. 49): the trial cap |
| `Lemma6_7/Cells.lean` | Lemma 6.7 (p. 48): fresh columns at a failed test |
| `Lemma6_7/Greedy.lean` | Lemma 6.7 (p. 48): the greedy insertion at one cell, and along a tree |
| `Lemma6_7/Rows.lean` | Lemma 6.7 (p. 48): squared increments along changing histories |
| `Lemma6_9.lean` | Lemma 6.9 (Outgoing filters and near-band defects), pp. 50–52 |
| `Lemma6_9/Band.lean` | Lemma 6.9 (pp. 50–51): the transfer of one filter |
| `Lemma6_9/Closed.lean` | Lemma 6.9 (pp. 50–52), for the closed catalogs |
| `Lemma6_9/Helper.lean` | Lemma 6.9 (pp. 48, 50): the helper closure and the names of its histories |
| `Lemma6_9/Run.lean` | Lemma 6.9 (pp. 50–51): removal of all filters at one cell |
| `Proposition6_8.lean` | Proposition 6.8 (Localization into current groups), pp. 49–50 |
| `Proposition6_8/Expand.lean` | Proposition 6.8 (pp. 47–50): the outer primal expansions |
| `Proposition6_8/Form.lean` | Proposition 6.8 (pp. 49–50), preparation: the form of a cell on vector functions |
| `Proposition6_8/Leaf.lean` | Proposition 6.8 (pp. 49–50): one cell |
| `Proposition6_8/Names.lean` | Proposition 6.8 (pp. 47–50): names of the histories, sources, and sums over the active cells |
| `Proposition6_8/Search.lean` | Proposition 6.8 (p. 49): the binary search |
| `Proposition6_8/SmearedFilters.lean` | Proposition 6.8 (pp. 47–50), preparation: smeared filters |
| `SegmentData.lean` | Section 6 on one segment: the base columns as data of Proposition 6.8 |
| `SegmentLocalization.lean` | Proposition 6.8 on one segment |
| `TagGraph.lean` | The ambient tag graph of Section 6.1 (pp. 39-40) |
| `TreeGeometry.lean` | Section 6.2 on a tree of cells: the geometry at every retained cell |

## `Section07/` — Short blocks and the side estimate

| File | Content |
|---|---|
| `Lemma7_1.lean` | Lemma 7.1 (pp. 52–53): the weighted mixed-norm maximal inequality |
| `Lemma7_2.lean` | Lemma 7.2 (pp. 53–57): the short-block comparison |
| `Lemma7_2/Burst.lean` | Lemma 7.2 (p. 56): the return to the continuous form by bursts |
| `Lemma7_2/BurstConstant.lean` | Lemma 7.2 (pp. 56–57): the constant `C_N(q)` and Lemma 7.1 for the burst inputs |
| `Lemma7_2/BurstNorms.lean` | Lemma 7.2 (p. 57): the mixed norms of the burst inputs |
| `Lemma7_2/Clip.lean` | Lemma 7.2 (pp. 54–56): the lattice-times-torus estimates and the clipping error |
| `Lemma7_2/ErrorSum.lean` | Lemma 7.2 (pp. 54–56): the sum of the errors over the intervals and the depths |
| `Lemma7_2/Interval.lean` | Lemma 7.2 (pp. 54–56): the bound for one summation interval |
| `Lemma7_2/IntervalSum.lean` | Lemma 7.2 (pp. 54–57): the sum over the intervals of one rectangle |
| `Lemma7_2/Levels.lean` | Lemma 7.2 (p. 54): the levels and positions of the rectangles, and the masks |
| `Lemma7_2/Lift.lean` | Lemma 7.2 (p. 54): the slow lattice and the fast torus |
| `Lemma7_2/Local.lean` | Lemma 7.2 (pp. 54–55): the local masses of the sampled functions, and the approximation |
| `Lemma7_2/Mass.lean` | Lemma 7.2 (pp. 54–55): the local masses on the sampling windows |
| `Lemma7_2/Minkowski.lean` | Lemma 7.2 (p. 55): Minkowski's inequality in the random signs |
| `Lemma7_2/Mixed.lean` | Lemma 7.2 (pp. 56–57): the Hölder inequalities of the last step |
| `Lemma7_2/NormalizedInputs.lean` | Lemma 7.2 (pp. 54–57): the assembly for normalized inputs |
| `Lemma7_2/Progressions.lean` | Lemma 7.2 (pp. 54–57): absolute progression estimates on the slow lattice and the fast torus |
| `Lemma7_2/RectangleBound.lean` | Lemma 7.2 (pp. 54–57): the bound for one rectangle of leaf depths |
| `Lemma7_2/Rectangles.lean` | Lemma 7.2 (p. 54): the rectangles of leaf depths |
| `Lemma7_2/Return.lean` | Lemma 7.2 (pp. 55–56): the randomized sampled form is bounded by the burst forms |
| `Lemma7_2/Sample.lean` | Lemma 7.2 (p. 54): replacing the kernel by a sampled value |
| `Lemma7_2/SampledForm.lean` | Lemma 7.2 (pp. 54–55): the sampled form and the first replacement |
| `Lemma7_2/SignMean.lean` | Lemma 7.2 (pp. 55–56): the mean over the signs of the errors of one interval |
| `Lemma7_2/Tools.lean` | Lemma 7.2 (pp. 54–57): clipping, bursts, positions and exponents |
| `Lemma7_2/Torus.lean` | Lemma 7.2 (p. 55): the quadratic randomization on the fast torus |
| `Lemma7_3.lean` | Lemma 7.3 (p. 58): variation on certified endpoint cells |
| `Lemma7_3/Cut.lean` | Lemma 7.3 (p. 58): restrictions to unions of cells and the direct sums of local projections |
| `Lemma7_3/NestedIncrements.lean` | Lemma 7.3 (p. 58): increments of nested projections on a collection of depth intervals |
| `Lemma7_3/Rows.lean` | Lemma 7.3 (p. 58): Lemma 3.4 for direct sums of local projections |
| `Lemma7_3/Usable.lean` | Lemma 7.3 (p. 58): usable endpoint spaces and Bessel bounds across groups |
| `Lemma7_4.lean` | Lemma 7.4 (pp. 60–61): side stacks |
| `Lemma7_4/Prefix.lean` | Lemma 7.4 (pp. 60–61): binary prefixes and overlaps of windows |
| `Lemma7_4/Rolling.lean` | Lemma 7.4 (pp. 60–61): the rolling input |
| `Lemma7_4/Stack.lean` | Lemma 7.4 (pp. 60–61): fixed vector stacks |
| `Lemma7_4/Transfer.lean` | Lemma 7.4 (pp. 60–61): the averaged products of the transfer |
| `Proposition7_5.lean` | Proposition 7.5 (Side estimate), pp. 62–63 |
| `Proposition7_5/Band.lean` | Proposition 7.5 (p. 62): the near-band estimate (19) |
| `Proposition7_5/Cuts.lean` | Section 7.6 (pp. 61–62): hulls and common cuts |
| `Proposition7_5/Form.lean` | Proposition 7.5 (pp. 59–62): the local form on scalar inputs, by role |
| `Proposition7_5/Freeze.lean` | Section 7.4 (pp. 59–60): frozen complements |
| `Proposition7_5/Link.lean` | Proposition 7.5: the link with Lemmas 7.3 and 7.4 |
| `Proposition7_5/Near.lean` | Proposition 7.5 (pp. 60–62): the coupled near-band terms of one offset |
| `Proposition7_5/Piece.lean` | Proposition 7.5 (p. 62): one piece of the sparse decomposition |
| `Proposition7_5/Power.lean` | Section 7.4 (p. 59): power estimates |
| `Proposition7_5/Signs.lean` | Proposition 7.5 (p. 61): the randomization of the fixed stacks |
| `Proposition7_5/Split.lean` | Proposition 7.5 (pp. 62–63): absolute terms, powered terms, and the cell minimum |
| `Proposition7_5/Tree.lean` | Proposition 7.5 (p. 62): the sparse stopping decomposition of a hull |
| `Sides/ChainColoring.lean` | Chain coloring |
| `Sides/FixedSideStacks.lean` | Fixed side stacks |
| `Sides/GroupPathPower.lean` | Group path power |
| `Sides/HigherSideMoments.lean` | Higher side moments |
| `Sides/HullFirstCrossing.lean` | Hull first crossing |
| `Sides/HullLogarithmicCaps.lean` | Hull logarithmic caps |
| `Sides/HullSparseCharging.lean` | Hull sparse charging |
| `Sides/IndependentSideSigns.lean` | Independent side signs |
| `Sides/Minimum.lean` | Minimum |
| `Sides/RollingEnergy.lean` | Rolling energy |
| `Sides/SideBounds.lean` | Section 7: elementary bounds for pairs of sides |
| `Uses/Attempt.lean` | One attempt of Section 10.1 in the notation of Sections 7 and 8 |
| `Uses/BandEnergy.lean` | The energy of a band stack |
| `Uses/BaseArguments.lean` | The four arguments of Section 6 as functions on the root |
| `Uses/CatalogLabels.lean` | Permanent labels for the catalogue of Proposition 6.8 |
| `Uses/Cell.lean` | The link between Section 6 and Sections 7-8: one cell |
| `Uses/CoupledAverages.lean` | Smeared words as coupled averages, and the frozen outputs at one cell |
| `Uses/HelperClosure.lean` | The helper closure for the sides of a leaf, and the conditions of a use |
| `Uses/HelperLabels.lean` | Permanent labels for the helper catalogue |
| `Uses/Histories.lean` | Histories of averages and their bands on the root |
| `Uses/NearBand.lean` | The near-band defects of Lemma 6.9 as coupled band sums on the root |
| `Uses/Separation.lean` | Lemma 6.5 for the groups of one attempt: the separation condition `Sepd` |
| `Uses/TransferSteps.lean` | The transfer steps of a leaf |
| `Uses/Use.lean` | One use of a leaf, with all inputs on the root |

## `Section08/` — Modes, heights and the linear side

| File | Content |
|---|---|
| `Core/Estimates.lean` | Propositions 8.9 and 8.12 for the mode construction, and the core estimates of Section 9 |
| `Core/Kernel.lean` | The link between the localized forms and the core estimates |
| `Leaves/Attempt.lean` | One attempt |
| `Leaves/AttemptSum.lean` | The sum over the leaves of an attempt |
| `Leaves/Estimate.lean` | The estimate of one leaf outside of one family of stopped cells |
| `Leaves/InvisibleUses.lean` | The invisible uses of one leaf of an attempt |
| `Leaves/ModeEstimate.lean` | The estimate of one leaf, for the mode construction |
| `Leaves/NumericalConditions.lean` | The numerical conditions for the leaves of an attempt |
| `Leaves/Overhead.lean` | The small overhead of Section 10.3 |
| `Leaves/RemainingUses.lean` | The remaining uses of an attempt |
| `Leaves/Sum.lean` | The sum over the leaves of an attempt |
| `Leaves/VisibleUses.lean` | The visible uses of one leaf of an attempt |
| `Lemma8_1.lean` | Lemma 8.1 (pp. 64-66): first-match expansion and bounded lift |
| `Lemma8_1/Cut.lean` | Lemma 8.1 (pp. 64-65): the branch cutoff and the gauge atom |
| `Lemma8_1/Expand.lean` | Lemma 8.1 (pp. 64-65): the expansion at a first match |
| `Lemma8_1/Lift.lean` | Lemma 8.1 (pp. 65-66): the bounded pointwise lift |
| `Lemma8_11.lean` | Lemma 8.11 (pp. 75-76): component-size comparison |
| `Lemma8_2.lean` | Lemma 8.2 of the manuscript (pp. 67-68) |
| `Lemma8_3.lean` | Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent |
| `Lemma8_3/Final.lean` | Lemma 8.3 of the manuscript, full statement (pp. 68-69) |
| `Lemma8_4_and_8_10.lean` | Lemmas 8.4 and 8.10 of the manuscript (pp. 67-75) |
| `Lemma8_5_and_8_6.lean` | Lemmas 8.5 and 8.6 of the manuscript, exactly as printed (pp. 69-70) |
| `Lemma8_7.lean` | Lemma 8.7 (pp. 70-71): separated mode rows |
| `Lemma8_7/Phase.lean` | Lemma 8.7 (pp. 70-71): the oscillatory estimate for nonadjacent modes |
| `Lemma8_8.lean` | Lemma 8.8 (pp. 71-72): composition with the lift and the main histories |
| `Modes/AttemptSource.lean` | The input of the mode construction for the attempts of Section 10.1 |
| `Modes/BlockLength.lean` | The size of the block length (table of Section 10.3) |
| `Modes/Catalog.lean` | Sections 8.2-8.4: from the expansions of Lemma 8.1 to the mode data |
| `Modes/CountingData.lean` | The conditions `GData.Ok` for the mode construction of Section 8 |
| `Modes/Existence.lean` | Lemma 8.1 for all columns of all groups, with the parameters of Section 8.3 |
| `Modes/FirstMatch.lean` | Lemma 8.1: one first-match expansion as labelled data |
| `Modes/Gauge.lean` | Section 8.1: the common gauge of a group |
| `Modes/Heights.lean` | The heights for one attempt |
| `Modes/Labels.lean` | Section 8.1-8.2: the permanent labels of the modes |
| `Modes/LeafData.lean` | The mode construction for one leaf of an attempt |
| `Modes/Lift.lean` | Section 8.1-8.2: the mode construction satisfies `ModeIn.Ok` and `LiftIn.Ok` |
| `Modes/Multiplier.lean` | Section 8.3 (p. 66): the common progression multiplier |
| `Modes/Offsets.lean` | Section 8.1: the choice of the branch offsets |
| `Modes/Source.lean` | The input of the mode construction for one attempt |
| `Outputs/Amplitudes.lean` | The amplitudes of the frozen outputs on small cells |
| `Outputs/Attempt.lean` | All conditions `Loc` for the outputs of an attempt |
| `Outputs/Counts.lean` | Counts and choices for a leaf of an attempt |
| `Outputs/Localized.lean` | The localized outputs of one attempt satisfy `Loc` |
| `Outputs/Whole.lean` | The whole outputs of an attempt |
| `Pairs/AllPatterns.lean` | The hypothesis `hpair` of `leaf_bound` for an attempt |
| `Pairs/Attempt.lean` | The terms with exactly two sides, for an attempt |
| `Pairs/AttemptHypothesis.lean` | The hypothesis `hpair` for an attempt |
| `Pairs/Blocks.lean` | The blocks of the near-band terms |
| `Pairs/ClearedSlots.lean` | The masks of the cleared slots of a leaf |
| `Pairs/ComplementStacks.lean` | The complementary band stacks |
| `Pairs/Leaf.lean` | The terms with exactly two sides: from one use to the whole leaf |
| `Pairs/LeafHypothesis.lean` | The hypothesis `hpair` of `leaf_bound` for one pair of sides |
| `Pairs/LeafWords.lean` | The words of a leaf and its transfer steps |
| `Pairs/NearBandData.lean` | The near-band terms of one transfer step and one offset satisfy `NDat.Ok` |
| `Pairs/Patterns.lean` | The six patterns with exactly two sides |
| `Pairs/TransferSlots.lean` | The two complements of a transfer step |
| `Pairs/TwoSides.lean` | The terms with exactly two sides of one leaf |
| `Pairs/Variation.lean` | The variation of the complements inside the blocks |
| `Proposition8_12.lean` | Proposition 8.12 (pp. 76-77): the top count |
| `Proposition8_12/Tops.lean` | Proposition 8.12 (pp. 76-77): first tops |
| `Proposition8_9.lean` | Proposition 8.9 (pp. 72-73): square energy of the linear side |
| `Proposition8_9/Chain.lean` | Proposition 8.9 (pp. 72-73): chains of side components |
| `Proposition8_9/Events.lean` | Proposition 8.9 (pp. 72-73): the events of one group and their levels |
| `Proposition8_9/Rows.lean` | Proposition 8.9 (pp. 72-73): Lemma 8.7 for the events of one group |
| `Sides/Basic.lean` | The sides of a localized role |
| `Sides/Budgets.lean` | The square budgets of the sides at their uses |
| `Sides/Complements.lean` | The full complements, and the third basic side |
| `Sides/Cuts.lean` | The sides on the lattice cells: budgets, cuts and the exact split |
| `Sides/HelperSpace.lean` | The sides in the vector space of the helper catalogue |
| `Sides/Rolling.lean` | The basic rolling role |
| `Sides/Stacks.lean` | The sides as vector functions, and Lemma 7.4 |
| `Tools/HeightScalarAssembly.lean` | Lemma 3.5: logarithmic covers and the number of scales |
| `Tools/HeightScaleCorrection.lean` | Lemma 3.5 (2): the dependence on the dimension |
| `Tools/HeightSeparatedChain.lean` | Height separated chain |

## `Section09/` — Sparse progression counting and the core terms

| File | Content |
|---|---|
| `Equation29/Arguments.lean` | Equation (29) (pp. 78-79): the selected arguments have the form used in the frequency tests |
| `Equation29/LocalForms.lean` | The local forms with the arguments (29) (pp. 78-79) |
| `Equation33/Amplitudes.lean` | The amplitudes `a'_j` in (33) (pp. 79, 81) |
| `Equation33/Basic.lean` | Equation (33) (pp. 78-81): from the local form to the tested component tuples |
| `Equation33/Bins.lean` | Equation (33) in dyadic bins, and the tested label tuples (pp. 81, 87) |
| `Equation33/BinsThreeRoles.lean` | Equation (33) in dyadic bins, three core roles (pp. 79-81, 87) |
| `Equation33/OffsetAverage.lean` | The average over the fresh offset, three core roles (pp. 78, 80-81) |
| `Equation33/ThreeRoles.lean` | Equation (33) with three core roles (pp. 78-81) |
| `Proposition9_2/Configurations.lean` | The label tuples of (33) satisfy the hypotheses of Proposition 9.2 (pp. 79-82, 87) |
| `Proposition9_2/Expand.lean` | The finite expansions of Section 9.2 (pp. 79-80) |
| `Proposition9_2/FrequencyTestFour.lean` | The frequency test for four core roles (pp. 79-80) |
| `Proposition9_2/FrequencyTestSide.lean` | Equation (32): the frequency test for three core roles and one side role (pp. 80-81) |
| `Proposition9_2/FrequencyTestThree.lean` | The frequency test for three core roles (pp. 80-81) |
| `Proposition9_2/Kernel.lean` | The Fourier transform of an admissible kernel (pp. 79-80) |
| `Proposition9_2/Masks.lean` | The first successful height (Section 9.1, p. 78, and the end of Section 9.2, p. 81) |
| `Proposition9_2/Statement.lean` | Proposition 9.2 (pp. 87-88): the data of the sparse-count lemma |
| `Proposition9_2/Torus.lean` | Section 9.2 (p. 79): the torus `H` and the Haar estimate |
| `Proposition9_2/TorusAmplitudes.lean` | Equation (30) (p. 79): torus amplitudes against the local size |
| `Proposition9_3.lean` | Proposition 9.3 (p. 89): interpolation and the sum over groups |
| `Proposition9_3/Cells.lean` | Proposition 9.3 on all retained cells: the data and the points (pp. 81, 87-90) |
| `Proposition9_3/CoreCount.lean` | Proposition 9.3 with the finite ranges of the tests (pp. 88-90) |
| `Proposition9_3/Expand.lean` | Equation (33) (p. 81): from the frequency tests to the binned expansion |
| `Proposition9_3/FiniteRanges.lean` | Proposition 9.3: the finite ranges of the bins, and Proposition 8.12 for all choices (pp. 76-77, 87-90) |
| `Proposition9_3/Global.lean` | Proposition 9.3 on all retained cells (pp. 87-90) |
| `Proposition9_3/GroupSums.lean` | Section 9.5 (pp. 88-90): the sums over groups, amplitude bins and frequency bands |
| `Proposition9_3/Parameters.lean` | The parameters of Section 8.3 (pp. 66-67) |
| `Proposition9_3/Statement.lean` | Proposition 9.3 (pp. 89-90): the powered estimate for the core terms |
| `Proposition9_3/Uses.lean` | The label tuples as actual uses: (28) for the tuples of (33) (pp. 76-77, 87-88) |
| `SparseCounting/ActualSlab.lean` | Actual slab |
| `SparseCounting/ColoredPathUniqueness.lean` | Lemma 9.1, p. 82: proper edge-coloring and four-step paths |
| `SparseCounting/ColoredProgressions.lean` | Colored progressions |
| `SparseCounting/CombinationCount.lean` | Combination count |
| `SparseCounting/CoreAmplitudePowers.lean` | Core amplitude powers |
| `SparseCounting/CoreSummation.lean` | Proposition 9.3: sums over amplitudes and groups |
| `SparseCounting/CountingBlocks.lean` | Counting blocks |
| `SparseCounting/CoverIndex.lean` | Cover index |
| `SparseCounting/DenseCoverIntegration.lean` | Dense cover integration |
| `SparseCounting/DifferencePacking.lean` | Difference packing |
| `SparseCounting/FiniteNeighborhoods.lean` | Finite neighborhoods |
| `SparseCounting/FutureCovers.lean` | Future covers |
| `SparseCounting/GeometryAccounting.lean` | Lemma 9.1: the separation of the ranges |
| `SparseCounting/GlobalMass.lean` | Global mass |
| `SparseCounting/GlobalOccurrences.lean` | Global occurrences |
| `SparseCounting/GreedyBlocks.lean` | Greedy blocks |
| `SparseCounting/GridApproximation.lean` | Grid approximation |
| `SparseCounting/GridClosure.lean` | Grid closure |
| `SparseCounting/GridDifferenceCovers.lean` | Grid difference covers |
| `SparseCounting/GridTransport.lean` | Grid transport |
| `SparseCounting/GrowthIntegration.lean` | Growth integration |
| `SparseCounting/KeyGeometry.lean` | Key geometry |
| `SparseCounting/KeyRanges.lean` | Key ranges |
| `SparseCounting/KeyRestriction.lean` | Key restriction |
| `SparseCounting/NeighborhoodReserves.lean` | Neighborhood reserves |
| `SparseCounting/OccurrenceIntegration.lean` | Occurrence integration |
| `SparseCounting/OrderedBlocks.lean` | Ordered blocks |
| `SparseCounting/OutputGeometry.lean` | Output geometry |
| `SparseCounting/ProgressionApplication.lean` | Progression application |
| `SparseCounting/ProgressionData.lean` | Progression data |
| `SparseCounting/RangeAccounting.lean` | Range accounting |
| `SparseCounting/RangeIntegration.lean` | Range integration |
| `SparseCounting/ResidualData.lean` | Residual data |
| `SparseCounting/RoleGrowth.lean` | Role growth |
| `SparseCounting/SlabIntegration.lean` | Slab integration |
| `SparseCounting/SlabLocalization.lean` | Slab localization |
| `SparseCounting/SlabOutputCount.lean` | Slab output count |
| `SparseCounting/SlabSeparation.lean` | Slab separation |
| `SparseCounting/SmallGrowth.lean` | Small growth |
| `SparseCounting/SparseAssembly.lean` | Sparse assembly |
| `SparseCounting/SparseBlockAccounting.lean` | Lemma 9.1, p. 83: numerical counting-block accounting |
| `SparseCounting/SparseColoredWalks.lean` | Sparse colored walks |
| `SparseCounting/SparseDensityPower.lean` | Sparse density power |
| `SparseCounting/SparseExponent.lean` | Sparse exponent |
| `SparseCounting/SparseNeighborhood.lean` | Sparse neighborhood |
| `SparseCounting/SparseNonfuture.lean` | Sparse nonfuture |
| `SparseCounting/SparsePairBudget.lean` | Lemma 9.1: pair-incidence mass bound |
| `SparseCounting/SumsetCovers.lean` | Sumset covers |
| `SparseCounting/TranslatedOutputs.lean` | Translated outputs |
| `SparseCounting/TranslatorSelection.lean` | Translator selection |
| `SparseCounting/UniformReserves.lean` | Uniform reserves |
| `TopCounts.lean` | Proposition 8.12 and Proposition 9.2 in Proposition 9.3 (pp. 88-90) |

## `Section10/` — Completion of the proof

| File | Content |
|---|---|
| `ActiveEstimate.lean` | Section 10.4: the base expansion from the active estimate of 10.3 |
| `ActualAbsorptionBridge.lean` | Actual absorption bridge |
| `BaseExpansion.lean` | The base expansion implies Theorem 1.1 |
| `ChronologicalCutoff.lean` | Chronological cutoff |
| `CoreSideSplit.lean` | Section 10.2: the split of the localized forms into cores and sides |
| `Exponents.lean` | Section 10.3: the order of the parameters (pp. 91-92) |
| `FinalAbsorption.lean` | Final absorption |
| `GroupDecomposition.lean` | Section 10.2, first step: the group decomposition (14) for one attempt |
| `ParameterCompletion.lean` | Parameter completion |
| `ParameterOrder.lean` | Parameter order |
| `Parameters/Attempt.lean` | Section 10.3: the size of the free parameters of a leaf |
| `Parameters/Budgets.lean` | Section 10.3: the budgets as functions of the accuracy, the delay and the pads |
| `Parameters/Choice.lean` | Section 10.3: the choice of the parameters |
| `Parameters/Classes.lean` | Section 10.3: the class of the powered costs |
| `Parameters/Errors.lean` | Section 10.3: the numerical errors of the core estimates |
| `Parameters/Leaf.lean` | Section 10.3: the parameters for one leaf |
| `Parameters/MainTerms.lean` | Section 10.3: the size of the powered costs of the core estimates |
| `Parameters/Tolerances.lean` | Section 10.3: the tolerances |
| `RestartCutoff.lean` | Restart cutoff |
| `Restarts.lean` | Sections 10.1 and 10.4: attempts, restarts and the base expansion (pp. 90-93) |
| `RetainedCells.lean` | Section 10.2: the estimate on retained cells from the numerical conditions |
| `Words.lean` | Section 10: the cells of the final reduction as words and grid cells |
| `UniformEstimate.lean` | Proposition 2.3 and Theorem 2.2 (pp. 4-5) |

## `Classical/` — Classical theorems cited by the paper

| File | Content |
|---|---|
| `ApWeights.lean` | `A_p` weights: products of `A_1` weights and prescribed characteristics |
| `Extrapolation.lean` | The extrapolation theorem of Rubio de Francia |
| `WeightedMaximalFunction.lean` | The maximal function of a weighted measure on the line |
| `WeightedMaximalTheorem.lean` | The scalar weighted maximal theorem |

## `Finite/` — Finite combinatorics and linear algebra

| File | Content |
|---|---|
| `AdaptiveRowBessel.lean` | Lemma 3.3: adaptive-row Bessel assembly and a finite level bound |
| `CommonNeighborEnergy.lean` | Lemma 9.1: the exact common-neighbor / second-moment step |
| `DyadicBlockIndexBounds.lean` | bounded aligned block indices for binary prefixes |
| `DyadicDistinctLengths.lean` | Lemma 3.3: each dyadic block length occurs at most once |
| `DyadicPrefixBlocks.lean` | Constructive binary-prefix decomposition (Lemma 3.3) |
| `DyadicWidthGrouping.lean` | unconditional grouping of a dyadic prefix by common widths |
| `FourStepWalkEnergy.lean` | Lemma 9.1: exact four-step walk counting and an energy lower bound |
| `HorizonHilbert.lean` | Projection products with a finite horizon |
| `LinearDyadicExpansion.lean` | Operator-valued dyadic prefixes without commutativity |
| `MultifamilyStops.lean` | Arbitrarily many simultaneous stopping families |
| `PrivateGramUpper.lean` | Lemma 3.2: two-sided quantitative finite private-column bounds |
| `Reductions.lean` | §2: scalar absorption and telescoping reductions |
| `RowCauchySchwarz.lean` | Lemma 3.4: removing the assumed finite Cauchy--Schwarz premise |

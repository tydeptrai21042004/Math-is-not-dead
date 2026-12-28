/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.Lemma3_1_and_3_3

/-!
# Section 2: stopping losses and abstract absorption

## Contents

1. Uniform abstract absorption (Section 2)
2. §2: four-family stopping loss and abstract absorption
-/

/-!
# Uniform abstract absorption (Section 2)

This is the precise SCALAR inference from a family of estimates
`C_N ≤ A + θ*C_N` to a bound independent of `N`.

## Main declarations

* Results: `uniform_absorption`, `uniform_packing_control`.
-/

namespace TrilinearHilbert

/-- A uniform-in-N absorption principle. -/
theorem uniform_absorption (C : ℕ → ℝ) (A θ : ℝ)
    (hθ : θ < 1) (h : ∀ N, C N ≤ A + θ * C N) :
    ∀ N, C N ≤ A / (1 - θ) := by
  intro N
  exact absorb_estimate A (C N) θ hθ (h N)

theorem uniform_packing_control (mass : ℕ → ℝ) (A ρ : ℝ)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hroot : 0 ≤ mass 0)
    (hstep : ∀ n, mass (n+1) ≤ ρ * mass n) (N : ℕ) :
    (∑ n ∈ Finset.range N, A * mass n) ≤ A * mass 0 / (1 - ρ) := by
  calc
    (∑ n ∈ Finset.range N, A * mass n)
        = A * (∑ n ∈ Finset.range N, mass n) := by
            rw [Finset.mul_sum]
    _ ≤ A * (mass 0 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left
            (packing_of_contracted_generations mass ρ hρ0 hρ1 hroot hstep N) hA
    _ = A * mass 0 / (1 - ρ) := by ring

end TrilinearHilbert

/-!
# §2: four-family stopping loss and abstract absorption

These statements formalize the numerical packing constants in the proof of
Lemma 2.4 (paper pp. 4–5).

## Main declarations

* Results: `four_stopping_families_bound`, `good_root_retains_three_quarters`, `normalized_absorption_all_depths`, `half_absorption_bound`.
-/

namespace TrilinearHilbert

/-- If each of four disjoint-or-overlapping exceptional families costs at
most one sixteenth of the parent, their *union* costs at most one quarter. The hypothesis uses an upper bound
for the mass of each family, so this
also applies without disjointness by subadditivity. -/
theorem four_stopping_families_bound
    (root s₀ s₁ s₂ s₃ : ℝ)
    (h₀ : s₀ ≤ root / 16)
    (h₁ : s₁ ≤ root / 16)
    (h₂ : s₂ ≤ root / 16)
    (h₃ : s₃ ≤ root / 16) :
    s₀ + s₁ + s₂ + s₃ ≤ root / 4 := by
  linarith

/-- Quantitative good-set lower bound `|E_J| ≥ 3|J|/4` in Lemma 2.4. -/
theorem good_root_retains_three_quarters
    (root s₀ s₁ s₂ s₃ : ℝ)
    (h₀ : s₀ ≤ root / 16)
    (h₁ : s₁ ≤ root / 16)
    (h₂ : s₂ ≤ root / 16)
    (h₃ : s₃ ≤ root / 16) :
    3 * root / 4 ≤ root - (s₀ + s₁ + s₂ + s₃) := by
  have h := four_stopping_families_bound root s₀ s₁ s₂ s₃ h₀ h₁ h₂ h₃
  linarith

/-- The normalized inequality `C_N ≤ A + c C_N` implies a uniform bound,
provided the analytic estimate has already been obtained. -/
theorem normalized_absorption_all_depths
    (C : ℕ → ℝ) (A c : ℝ)
    (hc : c < 1)
    (hestimate : ∀ N, C N ≤ A + c * C N) :
    ∀ N, C N ≤ A / (1 - c) := by
  exact uniform_absorption C A c hc hestimate

/-- Useful concrete parameter choice: `c ≤ 1/2` gives `C_N ≤ 2A`
when `A ≥ 0` and the one-depth estimate is available. -/
theorem half_absorption_bound
    (A C c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : C ≤ A + c * C) :
    C ≤ 2 * A := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hC]

end TrilinearHilbert

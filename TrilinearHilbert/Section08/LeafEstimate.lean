/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.ModeOutputs
import TrilinearHilbert.Section08.PairBlocks
import TrilinearHilbert.Section08.SidePairs
import TrilinearHilbert.Section08.Sides

/-!
# Section 8: the estimate for one leaf

## Contents

1. The estimate of one leaf outside of one family of stopped cells
2. The estimate of one leaf, for the mode construction
3. The sum over the leaves of an attempt
4. The remaining uses of an attempt
-/

/-!
# The estimate of one leaf outside of one family of stopped cells

* `iv_grid`, **`cut_set`** — the exceptional set of Proposition 8.12 and all first-crossing cuts become one family of stopped cells;
* `mur_all`, `err_sum` — the additive errors of the core estimates, summed over all uses;
* `gsm_zero` — group sums of forms with a factor which vanishes on the actual cells;
* **`leaf_bound`** — for one leaf, with four basic roles or with one rolling role: the sum of `|I| min(η, |H_I|)` over the kept cells is bounded by
  the core terms, the terms with one side, the terms with at least three sides, **and the terms with exactly two sides**.  The last ones enter
  through the hypothesis `hpair`; they are the subject of Proposition 7.5.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Near (Ok2 s1 cel cel_iff dpt dpt_cel Kp Spl spl_add spl_mono gsm gsm_congr one4 one4_o one4_ne bx4 pb rst cost3 cell_total)
open scoped Classical ENNReal

noncomputable section

/-! ### One family of stopped cells -/

section Stop

variable {L : GridLattice} {Q : GridCell}

/-- A cell inside the root, as a grid cell of the root. -/
theorem iv_grid {I : GridCell} (hI : cellInterval L I ⊆ cellInterval L Q) :
    cS (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I)) = cellInterval L I := by
  have h := Sec10.depth_le hI
  have h1 := Sec10.left_index L h
  have h2 := Sec10.scale_gs L h
  ext y
  show gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) y = gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I) ↔ _
  rw [gi_iff (L.scale_pos Q.1), h2, ← h1]
  first | done | exact Iff.rfl

/-- **The common stopped cells.**  `E₀` is an exceptional set of measure at most `e |Q|`, and `𝒟` a family of cuts of total length at most
`e' |Q|`. -/
theorem cut_set {e e' : ℝ} (he0 : 0 ≤ e) (he0' : 0 ≤ e') (he : e + e' < 1) (S : Finset GridCell)
    (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {E₀ : Set ℝ} (hE : (mur (cellLeft L Q) (L.scale Q.1)) E₀ ≤ ENNReal.ofReal (e * L.scale Q.1))
    (𝒟 : Finset GridCell) (hD : ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e' * L.scale Q.1)) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ (e + e') * L.scale Q.1 ∧
      ∀ I ∈ S, (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) →
        ¬ (cellInterval L I ⊆ E₀ ∪ ⋃ D ∈ 𝒟, cellInterval L D) ∧ Kp L 𝒟 I := by
  have hr := (L.scale_pos Q.1).le
  have hm : (mur (cellLeft L Q) (L.scale Q.1)) (E₀ ∪ ⋃ D ∈ 𝒟, cellInterval L D) ≤ ENNReal.ofReal ((e + e') * L.scale Q.1) := by
    refine (measure_union_le _ _).trans ?_
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg he0 hr) (mul_nonneg he0' hr)]
    refine add_le_add hE (le_trans ?_ hD)
    refine (measure_biUnion_finset_le 𝒟 fun D => cellInterval L D).trans (sum_le_sum fun D _ => ?_)
    refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
    exact ShortBlock.cell_vol L D
  obtain ⟨St, h1, h2, h3⟩ := Sec7.stop_set (add_nonneg he0 he0') he S hSQ hm
  refine ⟨St, h1, h2, fun I hI hno => ?_⟩
  have h4 := h3 I hI hno
  rw [iv_grid (hSQ I hI)] at h4
  refine ⟨h4, ?_⟩
  rintro ⟨D, hD', hsub⟩
  exact h4 fun y hy => Or.inr (Set.mem_iUnion₂.2 ⟨D, hD', hsub hy⟩)

end Stop

/-! ### The additive errors -/

section Errors

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

theorem mur_all (l : ℝ) {w : ℝ} (hw : 0 < w) : ((mur l w) Set.univ).toReal = w := by
  show (((volume : Measure ℝ).restrict (Ro l w)) Set.univ).toReal = w
  rw [Measure.restrict_apply_univ]
  show (volume (Set.Ico l (l + w))).toReal = w
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hw.le]

/-- **The additive errors of the core estimates** over all uses; `Mt` bounds the number of the uses on a path. -/
theorem err_sum {T : Finset GridCell} (hT : T ⊆ univ.biUnion (useC L Rt S Ac)) {Mt : ℕ}
    (hM : ∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) (Er : ℝ) :
    ∑ I ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) I.1 I.2)).toReal *
      (((univ.filter fun g => Ac g I.1 I.2).card : ℝ) * Er + 0) ≤ |Er| * Mt * L.scale Rt.1 := by
  have hw := L.scale_pos Rt.1
  obtain ⟨X, hX⟩ : ∃ X : ℕ × ℤ → ℝ, X = fun q => ∑ g, if Ac g q.1 q.2 then gs (L.scale Rt.1) q.1 else 0 := ⟨_, rfl⟩
  have hX0 : ∀ q, 0 ≤ X q := fun q => by
    rw [hX]
    refine sum_nonneg fun g _ => ?_
    by_cases h : Ac g q.1 q.2
    · rw [if_pos h]
      exact (gs_pos hw _).le
    · rw [if_neg h]
  -- the cells as pairs
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Σ _ : ℕ, ℤ), J = S.sigma fun s => Finset.Ico (0 : ℤ) (2 ^ s) := ⟨_, rfl⟩
  have hsub : T.image (gco L Rt) ⊆ J.image fun x => (x.1, x.2) := by
    intro q hq
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hq
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    obtain ⟨s, hs, c, hc, _, rfl⟩ := mem_useC.1 h1
    rw [gco_cel, hJ]
    exact mem_image.2 ⟨⟨s, c⟩, mem_sigma.2 ⟨hs, hc⟩, rfl⟩
  have hterm : ∀ q ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) q.1 q.2)).toReal *
      (((univ.filter fun g => Ac g q.1 q.2).card : ℝ) * Er + 0) ≤ |Er| * X q := by
    intro q hq
    obtain ⟨⟨s, c⟩, hx, rfl⟩ := mem_image.1 (hsub hq)
    rw [hJ] at hx
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (mem_sigma.1 hx).2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h1
    have hc : c = (n : ℤ) := hn
    subst hc
    have hn2 : n < 2 ^ s := by
      have h3 : (n : ℤ) < 2 ^ s := h2
      exact_mod_cast h3
    have h3 : ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) s (n : ℤ))).toReal = gs (L.scale Rt.1) s :=
      MSrc.cell_real hw (lpt_root hw hn2) (gi_lpt hw s (n : ℤ))
    have h4 : X (s, (n : ℤ)) = gs (L.scale Rt.1) s * ((univ.filter fun g => Ac g s (n : ℤ)).card : ℝ) := by
      rw [hX]
      show ∑ g, (if Ac g s (n : ℤ) then gs (L.scale Rt.1) s else 0) = _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    show ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) s (n : ℤ))).toReal *
      (((univ.filter fun g => Ac g s (n : ℤ)).card : ℝ) * Er + 0) ≤ |Er| * X (s, (n : ℤ))
    rw [h3, h4, add_zero]
    have h5 : 0 ≤ gs (L.scale Rt.1) s * ((univ.filter fun g => Ac g s (n : ℤ)).card : ℝ) := mul_nonneg (gs_pos hw s).le (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self Er) h5)
    ring
  have hinj : ∀ x ∈ J, ∀ y ∈ J, ((x.1, x.2) : ℕ × ℤ) = (y.1, y.2) → x = y := by
    rintro ⟨s, c⟩ _ ⟨s', c'⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1' : s = s' := h1
    have h2' : c = c' := h2
    rw [h1', h2']
  have hall : ∑ q ∈ T.image (gco L Rt), X q ≤ Mt * L.scale Rt.1 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hX0 q).trans ?_
    rw [sum_image hinj, hJ, sum_sigma]
    refine le_trans (le_of_eq ?_) (use_len hw hM)
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => congrFun hX (s, c)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hall (abs_nonneg Er)

/-- **Forms with a factor which vanishes on the actual cells** do not contribute. -/
theorem gsm_zero {c0 C0 : ℝ} (hc0 : 0 < c0) {wt : GridCell → ℝ → ℝ → ℂ} (hw : ∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I))
    {z : 𝒢 → GridCell → Fin 4 → ℝ → ℂ} (k : Fin 4) (h : ∀ g, ∀ I ∈ useC L Rt S Ac g, ∀ y ∈ cellInterval L I, z g I k y = 0) (I : GridCell) :
    gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) (z g I)) I = 0 := by
  refine sum_eq_zero fun g _ => ?_
  by_cases hI : I ∈ useC L Rt S Ac g
  · rw [if_pos hI]
    exact form_zero hc0 (hw g I hI) _ k (h g I hI)
  · rw [if_neg hI]

end Errors

/-! ### One leaf -/

/-- The bound of the core term per unit length. -/
def b4 (p : Inp) (C C0 θ η Cp τ A Am Bβ : ℝ) (K Dd Mt : ℕ) : ℝ :=
  η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet p.D).card *
    cQ p0 θ (128 * cK K (kD C0 K)) (cPl C p.dm p.H) Cp (bx A).toNat Dd) +
  |Er4 K (kD C0 K) p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ Am Bβ (hup (1 / 8192) p.J).card p.D| * Mt

/-- The bound of a term with one side per unit length. -/
def b3 (p : Inp) (C C0 θ η Cp τ A Sb Am Bβ : ℝ) (A₃ Dd Mt : ℕ) : ℝ :=
  η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet p.D).card *
    cQ p0 θ (256 * cE3 (A₃ + 1) A₃ (kD C0 (A₃ + 1 + (A₃ + 2)))) (cPl C p.dm p.H) Cp (bx A).toNat Dd) +
  |Er3 A₃ p.I₀ (kD C0 (A₃ + 1 + (A₃ + 2))) p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ Sb Am Bβ (hup (1 / 8192) p.J).card p.D| * Mt

/-- **The estimate of one leaf.**  `ro` is the rolling role, if there is one: its whole output is a side.  `E₀` is the exceptional set of
`tops_ex`.  The terms with exactly two sides are taken as a hypothesis `hpair`, with their own cuts `𝒟p`. -/
theorem leaf_bound : ∃ C₁ C₂ Cres : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*}
    [Fintype 𝒢] [Nonempty (Fin d')] {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    {𝔩 : Fin 4 → LiftIn d' (cellLeft L Rt) (L.scale Rt.1) 𝒢} {b : LBud} (_ : ∀ j, (𝔩 j).Ok H j b),
    Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr →
    ∀ {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)} (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ,
      (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) → (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf)
      {τ : ℝ} (hτ : 0 < τ) {E₀ : Set ℝ} {Dd K A₃ : ℕ} {Cp₀ Cp θ η A₁ A₂ A E m t e₀ e₁ mo : ℝ},
    -- the exceptional set of Proposition 8.12
    (∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E₀ Cp₀ b.NT j h t e) →
    (mur (cellLeft L Rt) (L.scale Rt.1)) E₀ ≤ ENNReal.ofReal (e₀ * L.scale Rt.1) → Cp₀ ≤ Cp → 16 * (t * E) ≤ Cp →
    1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 1 ≤ K → 0 ≤ b.Bβ → aMx p b A₁ A₂ ≤ A →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j,
      ‖RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤
        A₁ * gs (L.scale Rt.1) s) →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j, ‖cu (H.mΨ j) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)
      (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
        ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
          (𝔦.β j g (stdB p.K s) (gi (cellLeft L Rt) (L.scale Rt.1) ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs (L.scale Rt.1) s) →
    -- the outputs `V`, the sides `P`, and the rolling role `ro`
    ∀ {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ}, (∀ k g s, Ok2 (V k g s)) → (∀ k, PSide S (P k)) → ∀ ro : Option (Fin 4),
    (∀ k, ro ≠ some k → P k = 𝔦.sdP H (V k) k) →
    (∀ k, ro = some k → ∀ g s c, s ∈ S → 𝔦.Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k g s y = V k g s y) →
    -- the square budgets and the sizes
    0 < E → (∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1)) → 0 ≤ m → 4 * Real.sqrt m ≤ A →
    (∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (V k g (dpt Rt I)) I ≤ ENNReal.ofReal mo) → mo ≤ m → t * E ≤ mo →
    (∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (sdC L Rt (P k) g I) I ≤ ENNReal.ofReal m) →
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1),
      ∑ g, (S.filter fun s => 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) →
    -- the kernels and the power
    ∀ {c0 C0 q : ℝ}, 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ q → q ≤ 1 → ∀ {wt : GridCell → ℝ → ℝ → ℂ},
    (∀ g, ∀ I ∈ useC L Rt S 𝔦.Ac g, AdmissibleKernel L I c0 C0 (wt I)) →
    -- the terms with exactly two sides
    ∀ {𝒟p : Finset GridCell} {Ab Pw : ℝ≥0∞}, ∑ D ∈ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e₁ * L.scale Rt.1) →
    Spl L 𝒟p (univ.biUnion (useC L Rt S 𝔦.Ac)) q (fun I => ∑ b, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) I) Ab Pw →
    0 < t → 0 ≤ e₀ → 0 ≤ e₁ → e₀ + (20 / t + e₁) < 1 → ∀ T ⊆ univ.biUnion (useC L Rt S 𝔦.Ac),
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Rt ∧ Rt.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (e₀ + (20 / t + e₁)) * L.scale Rt.1 ∧
      ∑ I ∈ T.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I)) I‖ₑ ≤
        ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1) +
          4 * ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) +
          (Ab + ENNReal.ofReal η ^ (1 - q) * (Pw + 11 * cost3 q (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1))) := by
  obtain ⟨C₁, R₁, hC₁, hR₁, HP4⟩ := core4_lat
  obtain ⟨C₂, R₂, hC₂, hR₂, HP3⟩ := core3_lat
  refine ⟨C₁, C₂, max R₁ R₂, hC₁, hC₂, lt_of_lt_of_le hR₁ (le_max_left _ _), ?_⟩
  intro d' Prim L Rt 𝒢 _ _ 𝔦 p X nB S H 𝔩 b hL hcr fo hfo τ hτ E₀ Dd K A₃ Cp₀ Cp θ η A₁ A₂ A E m t e₀ e₁ mo HT hE₀ hCp₀ hCpt hCp hNT hθ hθ1 hη hK hBβ
    hAA hZ hV V P hV2 hP ro hB hW hE0 hE hm0 hmA hmO hmo htE hmS Mt hM c0 C0 q hc0 hC0 hq hq1 wt hw 𝒟p Ab Pw hDp hpair ht he₀ he₁ he T hT
  have hwd := L.scale_pos Rt.1
  have hsq : 0 ≤ ((p.dm : ℝ) + 1) ^ 2 := sq_nonneg _
  have hcr1 : R₁ * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr := (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq).trans hcr
  have hcr2 : R₂ * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr := (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq).trans hcr
  have hq0 : 0 < q := by linarith
  -- the cuts of the sides and of the terms with at least three sides
  choose 𝒟s a1 a2 a3 using fun k => side_cut H (hP k) hE0 (hE k) ht fo τ
  obtain ⟨hid, 𝒟r, _, r2, r3⟩ := basic_split hc0 hC0 hq hq1 hw (use_root H) hV2 hP hE0 hE hmO (ENNReal.ofReal_le_ofReal hmo) (by
      rw [← ENNReal.ofReal_mul ht.le]
      exact ENNReal.ofReal_le_ofReal htE) hmS (t := ENNReal.ofReal t) ⟨(ENNReal.ofReal_pos.2 ht).ne', ENNReal.ofReal_ne_top⟩
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟, 𝒟 = univ.biUnion 𝒟s ∪ 𝒟r ∪ 𝒟p := ⟨_, rfl⟩
  have hwt : ENNReal.ofReal (L.scale Rt.1) / ENNReal.ofReal t = ENNReal.ofReal (L.scale Rt.1 / t) := (ENNReal.ofReal_div_of_pos ht).symm
  have hlen : ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal ((20 / t + e₁) * L.scale Rt.1) := by
    have hq1' : 0 ≤ L.scale Rt.1 / t := div_nonneg hwd.le ht.le
    have k1 : ∑ D ∈ univ.biUnion 𝒟s, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (4 * (L.scale Rt.1 / t)) := by
      have k2 := Near.biU_len (L := L) 𝒟s (x := ENNReal.ofReal (L.scale Rt.1 / t)) fun k => (a2 k).trans (le_of_eq hwt)
      rw [Fintype.card_fin, Nat.cast_ofNat] at k2
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      exact k2
    have k3 : ∑ D ∈ 𝒟r, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (16 * (L.scale Rt.1 / t)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat, ← hwt]
      exact r2
    rw [h𝒟]
    refine (Near.union_len _ _ _).trans ((add_le_add ((Near.union_len _ _ _).trans (add_le_add k1 k3)) hDp).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hq1') (mul_nonneg (by norm_num) hq1'),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) hq1') (mul_nonneg (by norm_num) hq1')) (mul_nonneg he₁ hwd.le)]
    congr 1
    ring
  -- the stopped cells
  have hTR : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Rt := fun I hI => by
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    exact use_root H g I h1
  obtain ⟨St, t1, t2, t3⟩ := cut_set he₀ (add_nonneg (div_nonneg (by norm_num) ht.le) he₁) he T hTR hE₀ 𝒟 hlen
  refine ⟨St, t1, t2, ?_⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = E₀ ∪ ⋃ D ∈ 𝒟, cellInterval L D := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = T.filter fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J := ⟨_, rfl⟩
  rw [← hT']
  have hTT : T' ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) := by
    rw [hT']
    exact (filter_subset _ _).trans hT
  have hkeep : ∀ I ∈ T', ¬ (cellInterval L I ⊆ E') ∧ Kp L 𝒟 I := by
    intro I hI
    rw [hT'] at hI
    rw [hE']
    exact t3 I (mem_filter.1 hI).1 (mem_filter.1 hI).2
  have hwT : ∀ I ∈ T', AdmissibleKernel L I c0 C0 (wt I) := fun I hI => by
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hTT hI)
    exact hw g I h1
  have hEE : E₀ ⊆ E' := by
    rw [hE']
    exact Set.subset_union_left
  have hDE : ∀ k, ∀ D ∈ 𝒟s k, cellInterval L D ⊆ E' := by
    intro k D hD y hy
    rw [hE', h𝒟]
    exact Or.inr (Set.mem_iUnion₂.2 ⟨D, mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨k, mem_univ k, hD⟩)), hy⟩)
  have HT' : ∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E' Cp b.NT j h t e := fun j h hh t ht e he =>
    GData.Top.mono (𝔅 := p.bud X nB) (HT j h hh t ht e he) hEE hCp₀
  have hfin : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP k) (hE k) ENNReal.ofReal_ne_top
  -- the core part of the rolling role vanishes
  have hzero : ∀ k, ro = some k → ∀ g, ∀ I ∈ useC L Rt S 𝔦.Ac g, ∀ y ∈ cellInterval L I, coC L Rt (V k) (P k) g I y = 0 := by
    intro k hk g I hI y hy
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    exact coC_whole (hW k hk g s c hs hA) hy
  have hnull : ∀ B : ℝ≥0∞, ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖(0 : ℂ)‖ₑ ≤ B := by
    intro B
    refine le_trans (le_of_eq (sum_eq_zero fun I _ => ?_)) (zero_le B)
    rw [enorm_zero, min_eq_right (zero_le _), mul_zero]
  -- four core parts
  have c4 : ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖gsm (useC L Rt S 𝔦.Ac) (fun g I =>
      fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I‖ₑ ≤
        ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1) := by
    cases hro : ro with
    | none =>
      have hB' : ∀ k, P k = 𝔦.sdP H (V k) k := fun k => hB k (by
        rw [hro]
        exact fun h => Option.noConfusion h)
      refine (HP4 H hL hcr1 hfo hτ HT' hCp hNT hθ hθ1 hη hK hBβ hAA hZ hV hB' hTT (fun I hI => (hkeep I hI).1) hc0 hC0 hwT).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mur_all (cellLeft L Rt) hwd]
      refine (add_le_add le_rfl (err_sum hTT hM _)).trans (le_of_eq ?_)
      unfold b4
      ring
    | some k =>
      have e : ∀ I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I = 0 :=
        gsm_zero hc0 hw (z := fun g I k => coC L Rt (V k) (P k) g I) k (hzero k hro)
      refine le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) (hnull _)
      rw [e I]
  -- one side and three core parts
  have c3 : ∀ o, ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖gsm (useC L Rt S 𝔦.Ac) (fun g I =>
      fourLinearLocalForm (L.scale I.1) (wt I) (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I‖ₑ ≤
        ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) := by
    intro o
    by_cases ho : ∃ k, k ≠ o ∧ ro = some k
    · obtain ⟨k, hko, hk⟩ := ho
      have e : ∀ I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I = 0 :=
        gsm_zero hc0 hw (z := fun g I => one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I) k fun g I hI y hy => by
          show one4 o (fun k => sdC L Rt (P k) g I) (fun k => coC L Rt (V k) (P k) g I) k y = 0
          rw [one4_ne hko]
          exact hzero k hk g I hI y hy
      refine le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) (hnull _)
      rw [e I]
    · have hB' : ∀ k, k ≠ o → P k = 𝔦.sdP H (V k) k := fun k hk => hB k fun h => ho ⟨k, hk, h⟩
      have hsd := fun x => (a3 o E' (hDE o) x).trans hCpt
      have hSb : ∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → sT0 x (gs (L.scale Rt.1) s)
          (cut1 (cellLeft L Rt) (L.scale Rt.1) (P o) g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ≤ 4 * Real.sqrt m := by
        intro g s x hA
        have hx : x ∈ Ro (cellLeft L Rt) (L.scale Rt.1) := ModeIn.Ok.xR H (g := g) (s := s) hA
        exact sT0_sd (hP o) (hfin o) x hm0 (hmS o g _ (mem_useC.2 ⟨s, (H.rg g s _ hA).1, _, root_index hwd s hx, hA, rfl⟩))
      refine (HP3 H hL hcr2 hfo hτ o HT' hCp hNT hθ hθ1 hη hBβ hAA (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) hmA hZ hV hB' (hP o).ms (hfin o)
        hsd hSb hTT (fun I hI => (hkeep I hI).1) hc0 hC0 hwT).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mur_all (cellLeft L Rt) hwd]
      refine (add_le_add le_rfl (err_sum hTT hM _)).trans (le_of_eq ?_)
      unfold b3
      ring
  -- the assembly at the cells
  have hDr : 𝒟r ⊆ 𝒟 := by
    rw [h𝒟]
    exact subset_union_right.trans subset_union_left
  have hDpp : 𝒟p ⊆ 𝒟 := by
    rw [h𝒟]
    exact subset_union_right
  have hs := spl_add hq0 hq1 (spl_mono hDpp hpair) (spl_mono hDr r3)
  obtain ⟨Zc, hZc⟩ : ∃ Zc : Option (Fin 4) → GridCell → ℂ, Zc = fun o => match o with
      | none => gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I)
      | some o => gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Option (Fin 4) → ℝ≥0∞, Bc = fun o => match o with
      | none => ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1)
      | some _ => ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) := ⟨_, rfl⟩
  have h9 : ∀ I, ∑ o ∈ (univ : Finset (Option (Fin 4))), Zc o I =
      gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I +
        ∑ o, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I := by
    intro I
    rw [Fintype.sum_option, hZc]
  have hfinal := cell_total hq0 hq1 (univ : Finset (Option (Fin 4))) (Zc := Zc) (Ze := fun _ => 0) (Er := 0) (η := ENNReal.ofReal η) hTT
    (fun I hI => (hkeep I hI).2)
    (Z := gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I))) (fun I _ => by
      refine (hid I).trans ?_
      rw [h9 I]
      exact (add_assoc _ _ _).trans (add_zero _).symm) hs (Bc := Bc) (fun o _ => by
      rw [hZc, hBc]
      cases o with
      | none => exact c4
      | some o => exact c3 o) (le_of_eq (sum_eq_zero fun I _ => by
      show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
      rw [enorm_zero, mul_zero]))
  refine hfinal.trans (le_of_eq ?_)
  have hsum : ∑ o : Option (Fin 4), Bc o = ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1) +
      4 * ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) := by
    rw [Fintype.sum_option, hBc]
    congr 1
    show ∑ _o : Fin 4, ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum]
  show _ + (Ab + 0 + _) + 0 = _
  rw [add_zero, add_zero]

end

end TrilinearHilbert.Manuscript.Core

/-!
# The estimate of one leaf, for the mode construction

* `leaf_empty` — `leaf_bound` when there are no modes at all: every core part vanishes;
* `MSrc.vOut`, `MSrc.vSid` — the whole outputs and the sides of the four slots; a rolling slot `ro`, with its own localization `Λ`, is a side as a whole;
* `vOut_ok`, `vSid_side`, `vSid_bud`, `vSid_sup` — their measurability, square budgets and sizes;
* **`msrc_leaf`** — `leaf_bound` for the modes of `MSrc.mode`: the exceptional set comes from `tops_ex`, the Fourier series from `fo_ex`, the lifts from
  `lift_ok`, the amplitudes from `core_amp`, the budgets of the sides from `side_bud` and `roll_total`.  What remains are the numerical conditions, the
  offsets `OfsOk`, the bounds of the inputs, and the terms with exactly two sides.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd Cu)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel Kp Spl gsm one4 bx4 pb spl_mono spl_add cell_total cost3 union_len)
open scoped Classical ENNReal

noncomputable section

/-! ### No modes -/

/-- **The estimate of one leaf without modes.** -/
theorem leaf_empty {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] [IsEmpty (Fin d')]
    {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S) {η E m t e₀ e₁ mo : ℝ}
    {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} (hV2 : ∀ k g s, Ok2 (V k g s)) (hP : ∀ k, PSide S (P k)) (ro : Option (Fin 4))
    (hB : ∀ k, ro ≠ some k → P k = 𝔦.sdP H (V k) k)
    (hW : ∀ k, ro = some k → ∀ g s c, s ∈ S → 𝔦.Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k g s y = V k g s y)
    (hE0 : 0 < E) (hE : ∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1))
    (hmO : ∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (V k g (dpt Rt I)) I ≤ ENNReal.ofReal mo) (hmo : mo ≤ m) (htE : t * E ≤ mo)
    (hmS : ∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (sdC L Rt (P k) g I) I ≤ ENNReal.ofReal m) {c0 C0 q : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0)
    (hq : 2 / 3 ≤ q) (hq1 : q ≤ 1) {wt : GridCell → ℝ → ℝ → ℂ} (hw : ∀ g, ∀ I ∈ useC L Rt S 𝔦.Ac g, AdmissibleKernel L I c0 C0 (wt I))
    {𝒟p : Finset GridCell} {Ab Pw : ℝ≥0∞} (hDp : ∑ D ∈ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e₁ * L.scale Rt.1))
    (hpair : Spl L 𝒟p (univ.biUnion (useC L Rt S 𝔦.Ac)) q (fun I => ∑ b, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) I) Ab Pw)
    (ht : 0 < t) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (he : e₀ + (20 / t + e₁) < 1) {T : Finset GridCell} (hT : T ⊆ univ.biUnion (useC L Rt S 𝔦.Ac)) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Rt ∧ Rt.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (e₀ + (20 / t + e₁)) * L.scale Rt.1 ∧
      ∑ I ∈ T.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I)) I‖ₑ ≤
          Ab + ENNReal.ofReal η ^ (1 - q) * (Pw + 11 * cost3 q (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hwd := L.scale_pos Rt.1
  have hq0 : 0 < q := by linarith
  obtain ⟨hid, 𝒟r, _, r2, r3⟩ := basic_split hc0 hC0 hq hq1 hw (use_root H) hV2 hP hE0 hE hmO (ENNReal.ofReal_le_ofReal hmo) (by
      rw [← ENNReal.ofReal_mul ht.le]
      exact ENNReal.ofReal_le_ofReal htE) hmS (t := ENNReal.ofReal t) ⟨(ENNReal.ofReal_pos.2 ht).ne', ENNReal.ofReal_ne_top⟩
  have hwt : ENNReal.ofReal (L.scale Rt.1) / ENNReal.ofReal t = ENNReal.ofReal (L.scale Rt.1 / t) := (ENNReal.ofReal_div_of_pos ht).symm
  have hq1' : 0 ≤ L.scale Rt.1 / t := div_nonneg hwd.le ht.le
  -- the cuts
  have hlen : ∑ D ∈ 𝒟r ∪ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal ((20 / t + e₁) * L.scale Rt.1) := by
    have k3 : ∑ D ∈ 𝒟r, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (20 * (L.scale Rt.1 / t)) := by
      refine r2.trans ?_
      rw [hwt, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20), ENNReal.ofReal_ofNat]
      exact mul_le_mul_left (by norm_num) _
    refine (union_len _ _ _).trans ((add_le_add k3 hDp).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hq1') (mul_nonneg he₁ hwd.le)]
    congr 1
    ring
  have hTR : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Rt := fun I hI => by
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    exact use_root H g I h1
  obtain ⟨St, t1, t2, t3⟩ := cut_set he₀ (add_nonneg (div_nonneg (by norm_num) ht.le) he₁) he T hTR (E₀ := ∅) (by
    rw [measure_empty]
    exact zero_le _) (𝒟r ∪ 𝒟p) hlen
  refine ⟨St, t1, t2, ?_⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = T.filter fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J := ⟨_, rfl⟩
  rw [← hT']
  have hTT : T' ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) := by
    rw [hT']
    exact (filter_subset _ _).trans hT
  have hkeep : ∀ I ∈ T', Kp L (𝒟r ∪ 𝒟p) I := by
    intro I hI
    rw [hT'] at hI
    exact (t3 I (mem_filter.1 hI).1 (mem_filter.1 hI).2).2
  -- the core parts vanish
  have hzero : ∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, ∀ y ∈ cellInterval L I, coC L Rt (V k) (P k) g I y = 0 := by
    intro k g I hI y hy
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    by_cases hk : ro = some k
    · exact coC_whole (hW k hk g s c hs hA) hy
    · rw [hB k hk, coC_cel H k hA ((cel_iff L Rt s c y).1 hy)]
      unfold ModeIn.A
      exact sum_eq_zero fun m _ => isEmptyElim m
  have c4 : ∀ I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I = 0 :=
    gsm_zero hc0 hw (z := fun g I k => coC L Rt (V k) (P k) g I) 0 (hzero 0)
  have c3 : ∀ o I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I = 0 := by
    intro o
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ o := exists_ne o
    refine gsm_zero hc0 hw (z := fun g I => one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I) k fun g I hI y hy => ?_
    show one4 o (fun k => sdC L Rt (P k) g I) (fun k => coC L Rt (V k) (P k) g I) k y = 0
    have e1 : one4 o (fun k => sdC L Rt (P k) g I) (fun k => coC L Rt (V k) (P k) g I) k = coC L Rt (V k) (P k) g I := if_neg hk
    rw [e1]
    exact hzero k g I hI y hy
  -- the assembly
  have hs := spl_add hq0 hq1 (spl_mono subset_union_right hpair) (spl_mono subset_union_left r3)
  have hfinal := cell_total hq0 hq1 (∅ : Finset (Fin 4)) (Zc := fun _ _ => 0) (Bc := fun _ => 0) (Ze := fun _ => 0) (Er := 0) (η := ENNReal.ofReal η) hTT hkeep
    (Z := gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I))) (fun I _ => by
      have e1 := hid I
      rw [c4 I, sum_congr rfl fun o _ => c3 o I, sum_const_zero, zero_add, zero_add] at e1
      refine e1.trans ?_
      rw [sum_empty]
      exact ((add_zero _).trans (zero_add _)).symm) hs
    (fun o ho => absurd ho (notMem_empty o)) (le_of_eq (sum_eq_zero fun I _ => by
      show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
      rw [enorm_zero, mul_zero]))
  refine hfinal.trans (le_of_eq ?_)
  rw [sum_empty, zero_add, add_zero, add_zero]

/-! ### The outputs and the sides -/

namespace MSrc

section Outs

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ}
  {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ) {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ}

/-- **The whole outputs of the slots.**  `Λ` is the localization of the rolling slot, and `U` are its inputs by depth. -/
def vOut (ro : Option (Fin 4)) (Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢) (U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)) (k : Fin 4) (g : 𝒢) (s : ℕ) : ℝ → ℂ :=
  if ro = some k then Near.ph ((Λ k).rlO (U k) g s) else Near.ph ((lift H k).own g s)

/-- **The sides of the slots.** -/
def vSid (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (ro : Option (Fin 4)) (Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢) (U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)) (k : Fin 4) :
    𝒢 → ℕ → ℝ → ℂ :=
  if ro = some k then (Λ k).rlP (U k) S Ac else (𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H k).own g s)) k

variable {ro : Option (Fin 4)} {Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢}
  {U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)}

theorem vOut_ro {k : Fin 4} (h : ro = some k) (g : 𝒢) (s : ℕ) : vOut H ro Λ U k g s = Near.ph ((Λ k).rlO (U k) g s) := if_pos h

theorem vOut_ba {k : Fin 4} (h : ro ≠ some k) (g : 𝒢) (s : ℕ) : vOut H ro Λ U k g s = Near.ph ((lift H k).own g s) := if_neg h

theorem vOut_ok (k : Fin 4) (g : 𝒢) (s : ℕ) : Ok2 (vOut H ro Λ U k g s) := by
  unfold vOut
  by_cases h : ro = some k
  · rw [if_pos h]
    exact Near.ph_ok _
  · rw [if_neg h]
    exact Near.ph_ok _

variable (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S)

theorem vSid_ro {k : Fin 4} (h : ro = some k) : vSid H HM ro Λ U k = (Λ k).rlP (U k) S Ac := if_pos h

theorem vSid_ba {k : Fin 4} (h : ro ≠ some k) : vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (vOut H ro Λ U k) k := by
  have e : vOut H ro Λ U k = fun g s => Near.ph ((lift H k).own g s) := funext fun g => funext fun s => vOut_ba H h g s
  rw [e]
  exact if_neg h

theorem vSid_side (k : Fin 4) : PSide S (vSid H HM ro Λ U k) := by
  by_cases h : ro = some k
  · rw [vSid_ro H HM h]
    exact LocIn.rlP_side
  · rw [vSid_ba H HM h]
    exact sdP_side HM (fun g s => (vOut_ok H k g s).1) k

/-- On an actual cell the side of the rolling slot is the whole output. -/
theorem vSid_whole {k : Fin 4} (h : ro = some k) (g : 𝒢) (s : ℕ) (c : ℤ) (hs : s ∈ S) (hA : Ac g s c) (y : ℝ)
    (hy : gi (cellLeft L Rt) (L.scale Rt.1) s y = c) : vSid H HM ro Λ U k g s y = vOut H ro Λ U k g s y := by
  rw [vSid_ro H HM h, vOut_ro H h]
  exact LocIn.rlP_whole hs hA y hy

variable (L0 : ∀ j, 𝔪.Loc H.w0 p nB S Ac j b Az) (LO : ∀ j, (lift H j).Ok HM j b) (hF : ∀ j, InpB 𝔪 Ac j b.Φ)

include L0 LO hF in
/-- **The square budgets of the sides.** -/
theorem vSid_bud {Mt : ℕ} (hM : ∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt)
    {κ : ℝ} (hκ : 1 ≤ κ) (hO : ∀ j, OfsOk 𝔪 p.K S Ac j κ) (hS : ∀ k, ro = some k → ∃ (Sep : ℕ → Fin (Λ k).d → Fin (Λ k).d → Prop) (B W τ Dr : ℝ), ∀ a,
      Sepd (cellLeft L Rt) (L.scale Rt.1) (Λ k).birthΦ (Λ k).φΦ (Λ k).αΦ ((Λ k).bm a) (Λ k).Use Sep B W τ Dr)
    (hθ : ∀ k, ro = some k → ∑ a, ‖(Λ k).θ a‖ ≤ b.Θ) (hmk : ∀ k a j h m, (Λ k).mk a j h (m / 2) ⊆ (Λ k).mk a j (h + 1) m)
    (hU : ∀ k g s c, Ac g s c → (Λ k).Use g s c) {Qr : ℝ}
    (hQr : ∀ k, ro = some k → ∑ s ∈ S, ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s (actC Ac s) (U k s)‖ ^ 2 ≤ Qr * L.scale Rt.1) {E : ℝ}
    (hE1 : eSide p b Dm WΦ δc κ Mt ≤ E) (hE2 : 2 * b.Θ ^ 2 * Qr ≤ E) (k : Fin 4) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖vSid H HM ro Λ U k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1) := by
  have hw := L.scale_pos Rt.1
  by_cases h : ro = some k
  · rw [vSid_ro H HM h]
    refine (LocIn.roll_total hw (hmk k) (hS k h) (hθ k h) (hU k) (hQr k h)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * b.Θ ^ 2 * (Qr * L.scale Rt.1) = 2 * b.Θ ^ 2 * Qr * L.scale Rt.1 := by ring
      _ ≤ E * L.scale Rt.1 := mul_le_mul_of_nonneg_right hE2 hw.le
  · have e : vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H k).own g s)) k := if_neg h
    rw [e]
    exact (side_bud H (L0 k) HM (LO k) (hF k) hM hκ (hO k)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE1 hw.le))

include L0 LO hF in
/-- **The sizes of the outputs and of the sides** on the actual cells. -/
theorem vSid_sup (hθ : ∀ k, ro = some k → ∑ a, ‖(Λ k).θ a‖ ≤ b.Θ) (hbm : ∀ k a G h m, (Λ k).bm a G h (m / 2) ⊆ (Λ k).bm a G (h + 1) m)
    (hmk : ∀ k a j h m, (Λ k).mk a j h (m / 2) ⊆ (Λ k).mk a j (h + 1) m)
    (hUs : ∀ k, ro = some k → ∀ g s c, Ac g s c → ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s {c} (U k s)‖ ^ 2 ≤ 4 * gs (L.scale Rt.1) s) {m mo : ℝ}
    (hm1 : mSup 𝔪 Dm WΦ b ≤ m) (hm2 : 4 * b.Θ ^ 2 ≤ mo) (hm3 : b.Θ ^ 2 * b.Φ ≤ mo) (hmo : mo ≤ m) (k : Fin 4) (g : 𝒢) {I : GridCell} (hI : I ∈ useC L Rt S Ac g) :
    s1 L (vOut H ro Λ U k g (dpt Rt I)) I ≤ ENNReal.ofReal mo ∧ s1 L (sdC L Rt (vSid H HM ro Λ U k) g I) I ≤ ENNReal.ofReal m := by
  have hw := L.scale_pos Rt.1
  by_cases h : ro = some k
  · have key : s1 L (vOut H ro Λ U k g (dpt Rt I)) I ≤ ENNReal.ofReal mo := by
      obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
      rw [vOut_ro H h, dpt_cel]
      have k1 := LocIn.roll_cell hw (hbm k) (hmk k) (hθ k h) g s c (hUs k h g s c hA)
      have e : b.Θ ^ 2 * (4 * gs (L.scale Rt.1) s) = 4 * b.Θ ^ 2 * gs (L.scale Rt.1) s := by ring
      rw [e] at k1
      exact (s1_cu k1).trans (ENNReal.ofReal_le_ofReal hm2)
    refine ⟨key, le_trans (le_of_eq ?_) (key.trans (ENNReal.ofReal_le_ofReal hmo))⟩
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    refine s1_loc L fun y hy => ?_
    unfold sdC
    rw [Set.indicator_of_mem hy, dpt_cel]
    exact vSid_whole H HM h g s c hs hA y ((cel_iff L Rt s c y).1 hy)
  · obtain ⟨k1, k2⟩ := sup_bd H (L0 k) HM (LO k) (hF k) hI
    have e : vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H k).own g s)) k := if_neg h
    rw [vOut_ba H h, e]
    exact ⟨k1.trans (ENNReal.ofReal_le_ofReal hm3), k2.trans (ENNReal.ofReal_le_ofReal hm1)⟩

end Outs

/-! ### The leaf -/

/-- **The estimate of one leaf for the mode construction.** -/
theorem msrc_leaf : ∃ C₁ C₂ Cres : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢]
    {𝔪 : MSrc (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ) {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ}
    {S : Finset ℕ} {b : LBud} {Az : ℝ} (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (_ : ∀ j, 𝔪.Loc H.w0 p nB S Ac j b Az)
    (_ : ∀ j, InpB 𝔪 Ac j b.Φ), Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr → b.ρ = 2 → Real.sqrt (Dm * WΦ * Az) * Df ≤ b.Bβ → b.NG * p.D ≤ b.NT →
    -- the multiplicity, the offsets and the masks
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) →
    ∀ {κ : ℝ}, 1 ≤ κ → (∀ j, OfsOk 𝔪 p.K S Ac j κ) → 
    -- the rolling slot
    ∀ (ro : Option (Fin 4)) (Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢) (U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)) {Qr : ℝ},
    (∀ k, ro = some k → ∃ (Sep : ℕ → Fin (Λ k).d → Fin (Λ k).d → Prop) (B W τ Dr : ℝ), ∀ a,
      Sepd (cellLeft L Rt) (L.scale Rt.1) (Λ k).birthΦ (Λ k).φΦ (Λ k).αΦ ((Λ k).bm a) (Λ k).Use Sep B W τ Dr) →
    (∀ k, ro = some k → ∑ a, ‖(Λ k).θ a‖ ≤ b.Θ) → (∀ k a G h m, (Λ k).bm a G h (m / 2) ⊆ (Λ k).bm a G (h + 1) m) →
    (∀ k a j h m, (Λ k).mk a j h (m / 2) ⊆ (Λ k).mk a j (h + 1) m) → (∀ k g s c, Ac g s c → (Λ k).Use g s c) →
    (∀ k, ro = some k → ∑ s ∈ S, ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s (actC Ac s) (U k s)‖ ^ 2 ≤ Qr * L.scale Rt.1) →
    (∀ k, ro = some k → ∀ g s c, Ac g s c → ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s {c} (U k s)‖ ^ 2 ≤ 4 * gs (L.scale Rt.1) s) →
    -- the numerical conditions
    ∀ {τ ε θ η E m t e₁ A Cp mo : ℝ} {Dd K A₃ : ℕ}, 0 < τ → 0 < ε → 32 * ((8 * (p.κ ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2) ≤ τ ^ 2 →
    eSide p b Dm WΦ δc κ Mt ≤ E → 2 * b.Θ ^ 2 * Qr ≤ E → 0 < E → mSup 𝔪 Dm WΦ b ≤ m → 4 * b.Θ ^ 2 ≤ mo → b.Θ ^ 2 * b.Φ ≤ mo → mo ≤ m → t * E ≤ mo → 0 ≤ m → 4 * Real.sqrt m ≤ A →
    aMx p b (4 * azB Dm WΦ b) (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2) ≤ A → cTop p b τ A ε ≤ Cp → 16 * (t * E) ≤ Cp → 1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) →
    0 < θ → θ ≤ 1 / 240 → 0 < η → 1 ≤ K → 0 ≤ b.Bβ →
    -- the kernels, the power and the terms with exactly two sides
    ∀ {c0 C0 q : ℝ}, 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ q → q ≤ 1 → ∀ {wt : GridCell → ℝ → ℝ → ℂ},
    (∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I)) →
    ∀ {𝒟p : Finset GridCell} {Ab Pw : ℝ≥0∞}, ∑ D ∈ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e₁ * L.scale Rt.1) →
    Spl L 𝒟p (univ.biUnion (useC L Rt S Ac)) q (fun I => ∑ b', gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b') (fun k => sdC L Rt (vSid H HM ro Λ U k) g I) fun k => vOut H ro Λ U k g (dpt Rt I))) I) Ab Pw →
    0 < t → 0 ≤ e₁ → 4 * ε + (20 / t + e₁) < 1 → ∀ T ⊆ univ.biUnion (useC L Rt S Ac),
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Rt ∧ Rt.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (4 * ε + (20 / t + e₁)) * L.scale Rt.1 ∧
      ∑ I ∈ T.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => vOut H ro Λ U k g (dpt Rt I)) I‖ₑ ≤
        ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b (4 * azB Dm WΦ b) (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2)) b.Bβ K Dd Mt * L.scale Rt.1) +
          4 * ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b (4 * azB Dm WΦ b) (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2)) b.Bβ A₃ Dd Mt *
            L.scale Rt.1) +
          (Ab + ENNReal.ofReal η ^ (1 - q) * (Pw + 11 * cost3 q (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1))) := by
  obtain ⟨C₁, C₂, Cres, h1, h2, h3, LB⟩ := leaf_bound
  refine ⟨C₁, C₂, Cres, h1, h2, h3, ?_⟩
  intro L Rt 𝒢 _ 𝔪 p X Df Dm δc WΦ H Ac nB S b Az HM L0 hF hcr hρ hBβ hNT Mt hM κ hκ hO ro Λ U Qr hSr hθr hbm hmk hUse hQr hUs τ ε θ η E m t e₁ A Cp mo Dd K A₃
    hτ hε thr hE1 hE2 hE0 hm1 hm2 hm3 hmo htE hm0 hmA hAA hCp hCpt hCp1 hDd hθ hθ1 hη hK hB0 c0 C0 q hc0 hC0 hq hq1 wt hw 𝒟p Ab Pw hDp hpair ht he₁ he T hT
  have LO : ∀ j, (lift H j).Ok HM j b := fun j => lift_ok H (L0 j) HM hρ hBβ hNT
  have hE := vSid_bud H HM L0 LO hF (ro := ro) (Λ := Λ) (U := U) hM hκ hO hSr hθr hmk hUse hQr hE1 hE2
  have hsup := fun k g I (hI : I ∈ useC L Rt S Ac g) => vSid_sup H HM L0 LO hF (ro := ro) (Λ := Λ) (U := U) hθr hbm hmk hUs hm1 hm2 hm3 hmo k g hI
  have hB' : ∀ k, ro ≠ some k → vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (vOut H ro Λ U k) k := fun k hk => vSid_ba H HM hk
  have hW' : ∀ k, ro = some k → ∀ g s c, s ∈ S → Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → vSid H HM ro Λ U k g s y = vOut H ro Λ U k g s y :=
    fun k hk g s c hs hA y hy => vSid_whole H HM hk g s c hs hA y hy
  by_cases hd : Nonempty (Fin 𝔪.dd)
  · haveI := hd
    obtain ⟨fo, hfo⟩ := ModeIn.fo_ex HM
    obtain ⟨E₀, e1, e2⟩ := tops_ex HM LO hfo hτ (A := A) hε thr
    exact LB HM (𝔩 := fun j => lift H j) LO hcr hfo hτ e2 e1 hCp hCpt hCp1 hDd hθ hθ1 hη hK hB0 hAA (fun g s x hx j => (core_amp H (L0 j) HM (LO j) (hF j) g s x hx).1)
      (fun g s x hx j => (core_amp H (L0 j) HM (LO j) (hF j) g s x hx).2) (vOut_ok H) (vSid_side H HM) ro hB' hW' hE0 hE hm0 hmA (fun k g I hI => (hsup k g I hI).1) hmo htE
      (fun k g I hI => (hsup k g I hI).2) hM hc0 hC0 hq hq1 hw hDp hpair ht (mul_nonneg (by norm_num) hε.le) he₁ he T hT
  · haveI : IsEmpty (Fin 𝔪.dd) := not_nonempty_iff.1 hd
    obtain ⟨St, s1', s2, s3⟩ := leaf_empty HM (η := η) (vOut_ok H) (vSid_side H HM) ro hB' hW' hE0 hE (fun k g I hI => (hsup k g I hI).1) hmo htE
      (fun k g I hI => (hsup k g I hI).2) hc0 hC0 hq hq1 hw hDp hpair ht (e₀ := 4 * ε) (mul_nonneg (by norm_num) hε.le) he₁ he hT
    exact ⟨St, s1', s2, s3.trans le_add_self⟩

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# The sum over the leaves of an attempt

* `off_mono` — more stopped cells leave fewer cells;
* **`leaves_sum`** — if every leaf has the estimate of `leaf_bound` outside its own stopped cells, then the total form, which is the sum of the leaves up to
  a numerical error, has the sum of the bounds outside the union of all stopped cells and of the cells `St₀` stopped by the attempt;
* **`leaves_real`** — the same in the form of the conclusion of `RetainedBound`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Near (min_add4 min_esum)
open scoped Classical ENNReal

noncomputable section

variable {L : GridLattice} {Q : GridCell}

/-- The cells of `T` outside the stopped cells. -/
def offS (L : GridLattice) (T St : Finset GridCell) : Finset GridCell := T.filter fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J

theorem off_mono {T St St' : Finset GridCell} (h : St ⊆ St') : offS L T St' ⊆ offS L T St := by
  intro I hI
  obtain ⟨h1, h2⟩ := mem_filter.1 hI
  exact mem_filter.2 ⟨h1, fun ⟨J, hJ, hs⟩ => h2 ⟨J, h hJ, hs⟩⟩

/-- The length of a finite union of families of cells. -/
theorem bi_len {Λ : Type*} (St : Λ → Finset GridCell) (F : Finset Λ) : ∑ J ∈ F.biUnion St, L.scale J.1 ≤ ∑ l ∈ F, ∑ J ∈ St l, L.scale J.1 := by
  induction F using Finset.induction_on with
  | empty => exact le_rfl
  | insert l F hl ih =>
    rw [biUnion_insert, sum_insert hl]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun J _ => (L.scale_pos J.1).le)

/-- **The sum over the leaves.** -/
theorem leaves_sum {Λ : Type*} (F : Finset Λ) {T St₀ : Finset GridCell} {Z er : GridCell → ℂ} {z : Λ → GridCell → ℂ} {η Er : ℝ≥0∞} {B : Λ → ℝ≥0∞} {a a₀ : ℝ}
    (h0 : ∀ J ∈ St₀, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) (h0' : ∑ J ∈ St₀, L.scale J.1 ≤ a₀ * L.scale Q.1)
    (hZ : ∀ I ∈ offS L T St₀, Z I = ∑ l ∈ F, z l I + er I) (her : ∑ I ∈ offS L T St₀, ENNReal.ofReal (L.scale I.1) * ‖er I‖ₑ ≤ Er)
    (h : ∀ l ∈ F, ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ a * L.scale Q.1 ∧
      ∑ I ∈ offS L (offS L T St₀) St, ENNReal.ofReal (L.scale I.1) * min η ‖z l I‖ₑ ≤ B l) :
    ∃ St : Finset GridCell, St₀ ⊆ St ∧ (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (a₀ + F.card * a) * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ ∑ l ∈ F, B l + Er := by
  choose! St h1 h2 h3 using h
  have hp : ∀ J : GridCell, 0 ≤ L.scale J.1 := fun J => (L.scale_pos J.1).le
  refine ⟨St₀ ∪ F.biUnion St, subset_union_left, ?_, ?_, ?_⟩
  · intro J hJ
    rcases mem_union.1 hJ with hJ | hJ
    · exact h0 J hJ
    · obtain ⟨l, hl, hJ⟩ := mem_biUnion.1 hJ
      exact h1 l hl J hJ
  · have two : ∀ A B' : Finset GridCell, ∑ J ∈ A ∪ B', L.scale J.1 ≤ ∑ J ∈ A, L.scale J.1 + ∑ J ∈ B', L.scale J.1 := by
      intro A B'
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun J _ => hp J)
    have k1 : ∑ J ∈ F.biUnion St, L.scale J.1 ≤ ∑ l ∈ F, ∑ J ∈ St l, L.scale J.1 := bi_len St F
    have k3 := two St₀ (F.biUnion St)
    have k4 : ∑ l ∈ F, ∑ J ∈ St l, L.scale J.1 ≤ F.card * (a * L.scale Q.1) := by
      refine (sum_le_card_nsmul F _ (a * L.scale Q.1) h2).trans (le_of_eq ?_)
      rw [nsmul_eq_mul]
    refine k3.trans ((add_le_add h0' (k1.trans k4)).trans (le_of_eq ?_))
    ring
  · -- one cell
    have s0 : offS L T (St₀ ∪ F.biUnion St) ⊆ offS L T St₀ := off_mono subset_union_left
    have c1 : ∀ I ∈ offS L T (St₀ ∪ F.biUnion St), ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤
        ∑ l ∈ F, ENNReal.ofReal (L.scale I.1) * min η ‖z l I‖ₑ + ENNReal.ofReal (L.scale I.1) * ‖er I‖ₑ := by
      intro I hI
      rw [hZ I (s0 hI), ← mul_sum, ← mul_add]
      refine mul_le_mul_right ?_ _
      refine (min_le_min le_rfl (enorm_add_le _ _)).trans ((min_add4 η _ _).trans (add_le_add (min_esum η F fun l => z l I) (min_le_right _ _)))
    refine (sum_le_sum c1).trans ?_
    rw [sum_add_distrib, sum_comm]
    refine add_le_add (sum_le_sum fun l hl => le_trans ?_ (h3 l hl)) ((sum_le_sum_of_subset s0).trans her)
    refine sum_le_sum_of_subset fun I hI => ?_
    obtain ⟨g1, g2⟩ := mem_filter.1 hI
    exact mem_filter.2 ⟨s0 hI, fun ⟨J, hJ, hs⟩ => g2 ⟨J, mem_union_right _ (mem_biUnion.2 ⟨l, hl, hJ⟩), hs⟩⟩

/-- **The passage to real sums**, as in the conclusion of `RetainedBound`. -/
theorem leaves_real {T : Finset GridCell} {Z : GridCell → ℂ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (h : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖Z I‖ₑ ≤ ENNReal.ofReal B) : ∑ I ∈ T, L.scale I.1 * min η ‖Z I‖ ≤ B := by
  have e : ∀ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖Z I‖ₑ = ENNReal.ofReal (L.scale I.1 * min η ‖Z I‖) := by
    intro I _
    rw [ENNReal.ofReal_mul (L.scale_pos I.1).le, ← ofReal_norm, ENNReal.ofReal_min]
  rw [sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg (L.scale_pos I.1).le (le_min hη (norm_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

end

end TrilinearHilbert.Manuscript.Core

/-!
# The remaining uses of an attempt

* `use_below` — the cells of the uses lie in the root;
* `fz_loc` — Lemma 7.3 for the freeze differences of a localized output, without modes;
* `fz_zero` — where no matched mask of the frozen cell is present, the frozen output vanishes;
* **`inv_bud`** — hence the whole outputs at such *invisible* uses have the budget of the freeze differences;
* **`inv_spl`** — uses at which all four whole outputs are sides;
* `spl_stop` — a splitting with cuts as an estimate outside stopped cells;
* **`shallow`** — the cells of small depth, estimated trivially.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero
open Side (Sepd Cu uS uS_meas varB_73 vwD)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel Kp Spl gsm gsm_congr spl_congr tr4 tri_slot tri_spl min_add4 cost3 depth_len)
open scoped Classical ENNReal

noncomputable section

section Uses

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

theorem use_below (g : 𝒢) : ∀ I ∈ useC L Rt S Ac g, cellInterval L I ⊆ cellInterval L Rt := by
  intro I hI
  obtain ⟨s, _, c, hc, _, rfl⟩ := mem_useC.1 hI
  exact (wo_cel hc).1

end Uses

/-! ### The freeze differences -/

theorem ph_zero_ae (d : ℕ) (l w : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), Near.ph (0 : LV d l w) y = 0 := by
  have h1 : Near.ph (0 : LV d l w) = fun y => (0 : Lp ℂ 2 (volume : Measure ℝ)) y := by
    funext y
    exact congrArg (fun G : Lp ℂ 2 (volume : Measure ℝ) => G y) (map_zero (physL (I := Ro l w) measurableSet_Ico d))
  rw [h1]
  exact Lp.coeFn_zero ℂ 2 volume

section Freeze

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔏 : LocIn l w 𝒢} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

/-- **Lemma 7.3 for the freeze differences.** -/
theorem fz_loc (hw : 0 < w) {D Θ Φ : ℝ} {m K : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm)
    (hmk : ∀ a i, Fam l w D (𝔏.mk a i) 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ) (hu : ∀ a, (𝔏.u a).length ≤ m) (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hF : ‖𝔏.F‖ ^ 2 ≤ Φ * w)
    (S1 : ∀ s ∈ S, 4 * K ≤ s) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c) :
    ∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2 ≤
      ((5 * K : ℕ) : ℝ) * (Θ ^ 2 * (2 * vwD D (m + 1) ^ 2 * Φ)) * w := by
  obtain ⟨Sep, BΦ, WΦ, τ, Dm, hS⟩ := hS
  have hvb := varB_73 (Use := 𝔏.Use) hw hD 𝔏.hΦ 𝔏.θ hmk hS hu 𝔏.F
  have h1 : ∑ g, ∑ k : S, ‖Cu 𝔏.d l w k.1 {c | 𝔏.Use g k.1 c} (𝔏.rlO (fun _ => 𝔏.F) g k.1 - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K k.1)))‖ ^ 2 ≤
      ((5 * K : ℕ) : ℝ) * ((∑ a, ‖𝔏.θ a‖) ^ 2 * (2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2)) :=
    hvb S (fun k => (stdS K).ub (stdB K k.1)) (fun k => k.1) (5 * K) (by omega) (fun k => Sec7.ub_le hK (S1 k.1 k.2)) (fz_ov hK S1)
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (∑ a, ‖𝔏.θ a‖) ^ 2 * (2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2) ≤ Θ ^ 2 * (2 * vwD D (m + 1) ^ 2 * Φ) * w := by
    have h3 := pow_le_pow_left₀ h0 hθ 2
    have h4 : 2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2 ≤ 2 * vwD D (m + 1) ^ 2 * (Φ * w) := by
      have h5 : (0 : ℝ) ≤ 2 * vwD D (m + 1) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
      calc 2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2 = 2 * vwD D (m + 1) ^ 2 * ‖𝔏.F‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hF h5
    refine (mul_le_mul h3 h4 (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  refine le_trans (sum_le_sum fun g _ => ?_) (h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (le_of_eq (by ring))))
  rw [← Finset.sum_coe_sort S fun s => ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2]
  exact sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (cu_mono k.1 (fun x _ hx => hU g k.1 _ hx) _) 2

omit [Fintype 𝒢] in
/-- **The frozen output vanishes** on a cell where no matched mask of its ancestor is present. -/
theorem fz_zero (hw : 0 < w) (U : ℕ → LV 𝔏.d l w) (g : 𝒢) {n s : ℕ} {c : ℤ} (hn : n ≤ s)
    (h : pads 𝔏.bm g n (gi l w n (lpt l w s c)) = ∅) : RR (cS_meas l w s c) (𝔏.rlO U g n) = 0 := by
  obtain ⟨β, _, h2⟩ := zfr_cell hw 𝔏.hΦ 𝔏.θ 𝔏.bm 𝔏.mk 𝔏.u (U n) g (n := n) (h := s) (c₀ := gi l w n (lpt l w s c)) (c := c) fun x _ hx =>
    gi_coarse hw hn (hx.trans (gi_lpt hw s c).symm)
  refine h2.trans ?_
  rw [h]
  exact sum_empty

/-- **The whole outputs at invisible uses.** -/
theorem inv_bud (hw : 0 < w) {D Θ Φ : ℝ} {m K : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm)
    (hmk : ∀ a i, Fam l w D (𝔏.mk a i) 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ) (hu : ∀ a, (𝔏.u a).length ≤ m) (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hF : ‖𝔏.F‖ ^ 2 ≤ Φ * w)
    (S1 : ∀ s ∈ S, 4 * K ≤ s) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c)
    (hinv : ∀ g s c, Ac g s c → pads 𝔏.bm g ((stdS K).ub (stdB K s)) (gi l w ((stdS K).ub (stdB K s)) (lpt l w s c)) = ∅) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖𝔏.rlP (fun _ => 𝔏.F) S Ac g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (((5 * K : ℕ) : ℝ) * (Θ ^ 2 * (2 * vwD D (m + 1) ^ 2 * Φ)) * w) := by
  have h1 : ∀ g, ∀ s ∈ S, ∫⁻ y, ‖𝔏.rlP (fun _ => 𝔏.F) S Ac g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2) := by
    intro g s hs
    obtain ⟨n, hn⟩ : ∃ n, n = (stdS K).ub (stdB K s) := ⟨_, rfl⟩
    have hns : n ≤ s := by
      rw [hn]
      exact Sec7.ub_le hK (S1 s hs)
    rw [← hn]
    -- the frozen output vanishes almost everywhere on the actual cells
    have k0 : ∀ c : ℤ, ∀ᵐ y ∂(volume : Measure ℝ), Ac g s c → gi l w s y = c → Near.ph (𝔏.rlO (fun _ => 𝔏.F) g n) y = 0 := by
      intro c
      by_cases hc : Ac g s c
      · have k1 := fz_zero (𝔏 := 𝔏) hw (fun _ => 𝔏.F) g hns (by
          have := hinv g s c hc
          rw [← hn] at this
          exact this)
        filter_upwards [ph_rr (cS_meas l w s c) (𝔏.rlO (fun _ => 𝔏.F) g n), ph_zero_ae 𝔏.d l w] with y a1 a2 _ hy
        rw [← a1 hy, k1]
        exact a2
      · exact Filter.Eventually.of_forall fun y h => absurd h hc
    refine le_trans (lintegral_mono_ae ?_) (Near.ph_sq _)
    filter_upwards [Near.ph_cut s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g n), ae_all_iff.2 k0,
      Near.ph_sub (𝔏.rlO (fun _ => 𝔏.F) g s) (𝔏.rlO (fun _ => 𝔏.F) g n)] with y a1 a2 a3
    by_cases h : s ∈ S ∧ Ac g s (gi l w s y)
    · have e : 𝔏.rlP (fun _ => 𝔏.F) S Ac g s y = Near.ph (𝔏.rlO (fun _ => 𝔏.F) g s) y := if_pos h
      rw [e, a1 h.2, a3, a2 _ h.2 rfl, sub_zero]
    · have e : 𝔏.rlP (fun _ => 𝔏.F) S Ac g s y = 0 := if_neg h
      rw [e, enorm_zero, zero_pow two_ne_zero]
      exact zero_le _
  refine (sum_le_sum fun g _ => sum_le_sum fun s hs => h1 g s hs).trans ?_
  have e : ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2) =
      ENNReal.ofReal (∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun s _ => sq_nonneg _]
    exact sum_congr rfl fun g _ => (ENNReal.ofReal_sum_of_nonneg fun s _ => sq_nonneg _).symm
  rw [e]
  exact ENNReal.ofReal_le_ofReal (fz_loc hw hK hD hS hmk hu hθ hF S1 hU)

end Freeze

/-! ### Four sides -/

section Four

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

/-- **Uses at which all four whole outputs are sides.** -/
theorem inv_spl {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} (hP : ∀ k, PSide S (P k)) {E : ℝ} {m : ℝ≥0∞} (hE0 : 0 < E)
    (hE : ∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1))
    (hW : ∀ k g s c, s ∈ S → Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k g s y = V k g s y)
    (hm : ∀ k g, ∀ I ∈ useC L Rt S Ac g, s1 L (V k g (dpt Rt I)) I ≤ m) {c0 C0 q : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 / 3 ≤ q)
    {wt : GridCell → ℝ → ℝ → ℂ} (hw : ∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I)) {t : ℝ≥0∞} (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒟 : Finset GridCell, ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion (useC L Rt S Ac)) q (gsm (useC L Rt S Ac) fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
        fun k => V k g (dpt Rt I)) 0 (cost3 q t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ))
          (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hEn : ENNReal.ofReal E ≠ 0 ∧ ENNReal.ofReal E ≠ ⊤ := ⟨(ENNReal.ofReal_pos.2 hE0).ne', ENNReal.ofReal_ne_top⟩
  have hPf : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP k) (hE k) ENNReal.ofReal_ne_top
  -- on the cells of the uses the side is the whole output
  have hcell : ∀ k g, ∀ I ∈ useC L Rt S Ac g, ∀ y ∈ cellInterval L I, V k g (dpt Rt I) y = sdC L Rt (P k) g I y := by
    intro k g I hI y hy
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    unfold sdC
    rw [Set.indicator_of_mem hy, dpt_cel]
    exact (hW k g s c hs hA y ((cel_iff L Rt s c y).1 hy)).symm
  have hmS : ∀ g, ∀ I ∈ useC L Rt S Ac g, ∀ k, s1 L (sdC L Rt (P k) g I) I ≤ m := fun g I hI k =>
    le_trans (le_of_eq (s1_loc L (hcell k g I hI)).symm) (hm k g I hI)
  obtain ⟨𝒟, _, a2, a3⟩ := tri_spl (use_below (L := L) (Rt := Rt) (S := S) (Ac := Ac)) hq (tri_slot (Rt := Rt) hc0 hC0 hw
    (S := fun g I k => sdC L Rt (P k) g I) (V := fun g I k => sdC L Rt (P k) g I)
    (fun g I k => sdC_ok (hP k) (hPf k) g I) (fun g I k => sdC_ok (hP k) (hPf k) g I) hmS (fun k => side_Bud hE0.le (hE k)) 3) hEn hEn hEn ht
  refine ⟨𝒟, a2, spl_congr (fun I _ => gsm_congr (fun g I hI => ?_) I) a3⟩
  refine form_loc hc0 (hw g I hI) _ fun k y hy => ?_
  have e : tr4 3 (fun k => sdC L Rt (P k) g I) (fun k => sdC L Rt (P k) g I) k = sdC L Rt (P k) g I := ite_self _
  exact (hcell k g I hI y hy).trans (congrFun e y).symm

end Four

/-! ### Stopped cells -/

section Stops

variable {L : GridLattice} {Q : GridCell}

/-- **A splitting with cuts as an estimate outside stopped cells.** -/
theorem spl_stop {U 𝒟 : Finset GridCell} {q e : ℝ} {Z : GridCell → ℂ} {Ab Pw : ℝ≥0∞} {η : ℝ≥0∞} (hq : 0 < q) (hq1 : q ≤ 1) (h : Spl L 𝒟 U q Z Ab Pw)
    (hU : ∀ I ∈ U, cellInterval L I ⊆ cellInterval L Q) (hD : ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e * L.scale Q.1)) (he0 : 0 ≤ e)
    (he : e < 1) (T : Finset GridCell) (hT : T ⊆ U) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ e * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ Ab + η ^ (1 - q) * Pw := by
  obtain ⟨St, t1, t2, t3⟩ := cut_set (Q := Q) (e := 0) le_rfl he0 (by linarith) T (fun I hI => hU I (hT hI)) (E₀ := ∅) (by
    rw [measure_empty]
    exact zero_le _) 𝒟 hD
  rw [zero_add] at t2
  refine ⟨St, t1, t2, ?_⟩
  have hs : offS L T St ⊆ U := (filter_subset _ _).trans hT
  have hfinal := Near.cell_total hq hq1 (∅ : Finset (Fin 4)) (Z := Z) (Zs := Z) (Zc := fun _ _ => 0) (Bc := fun _ => 0) (Ze := fun _ => 0) (Er := 0)
    (η := η) hs (fun I hI => (t3 I (mem_filter.1 hI).1 (mem_filter.1 hI).2).2) (fun I _ => by
      rw [sum_empty]
      exact ((add_zero _).trans (zero_add _)).symm) h (fun o ho => absurd ho (notMem_empty o)) (le_of_eq (sum_eq_zero fun I _ => by
      show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
      rw [enorm_zero, mul_zero]))
  refine hfinal.trans (le_of_eq ?_)
  rw [sum_empty, zero_add, add_zero]

/-- **An estimate on the cells of the uses is an estimate on all cells**: the sums over the groups vanish elsewhere. -/
theorem stop_all {𝒢 : Type*} [Fintype 𝒢] {U : 𝒢 → Finset GridCell} {z : 𝒢 → GridCell → ℂ} {η B : ℝ≥0∞} (T St : Finset GridCell)
    (h : ∑ I ∈ offS L (T ∩ univ.biUnion U) St, ENNReal.ofReal (L.scale I.1) * min η ‖gsm U z I‖ₑ ≤ B) :
    ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min η ‖gsm U z I‖ₑ ≤ B := by
  refine le_trans (le_of_eq (sum_subset (fun I hI => ?_) fun I hI hn => ?_).symm) h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hI
    exact mem_filter.2 ⟨(mem_inter.1 h1).1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hI
    have h3 : gsm U z I = 0 := by
      refine sum_eq_zero fun g _ => if_neg fun hg => hn ?_
      exact mem_filter.2 ⟨mem_inter.2 ⟨h1, mem_biUnion.2 ⟨g, mem_univ g, hg⟩⟩, h2⟩
    rw [h3, enorm_zero, min_eq_right (zero_le _), mul_zero]

/-- **The cells of depth less than `n` below the root**, estimated trivially. -/
theorem shallow {T : Finset GridCell} (hT : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Q) {n : ℕ} (hn : ∀ I ∈ T, I.1 < Q.1 + n) (Z : GridCell → ℂ) (η : ℝ≥0∞) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ n * η * ENNReal.ofReal (L.scale Q.1) := by
  have h1 := depth_len (T := T) (J := Q) (d₀ := Q.1) (K := n) (fun I hI => ⟨Sec10.depth_le (hT I hI), hn I hI⟩) hT
  calc ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * η :=
        sum_le_sum fun I _ => mul_le_mul_right (min_le_left _ _) _
    _ = (∑ I ∈ T, ENNReal.ofReal (L.scale I.1)) * η := (sum_mul _ _ _).symm
    _ ≤ n * ENNReal.ofReal (L.scale Q.1) * η := mul_le_mul_left h1 _
    _ = n * η * ENNReal.ofReal (L.scale Q.1) := by ring

end Stops

end

end TrilinearHilbert.Manuscript.Core

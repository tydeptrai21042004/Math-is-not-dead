/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Lemma5_7_Scales

/-!
# Lemma 4.2 for charts in several variables (p. 15)

"The same statement holds for the multivariable charts introduced below."  `IsCh g H F` says that `F` is a
unimodular constant times a chart `e(B(z,z) + b(z)) ∑ χ(Vz - n) e((Vz)ᵀC(Vz - n))` of complexity at most `H`.

* `IsCh.conj`: complex conjugation, with the same complexity;
* `IsCh.comp_linear`: linear changes of the argument, in particular rescaling, with the same complexity;
* `IsCh.translate`: translation by any vector, with a complexity which does not depend on the vector;
* `IsCh.mul` (`Section05/Lemma5_7_Scales.lean`): products;
* **`lemma_4_2_multivariable`**: the four statements together.

The proof of the translation is the one of the paper: `Vh = m₀ + a₀` with `m₀ ∈ P ℤ^d` and `0 ≤ a₀ < P`.  The amplitude
is the one of `Atom.translate` for the atom with `θ = Vh`, translated by `1`, so its bounds are those of `Cx.translate`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open Finset Weyl
open Chart (ep ep_norm ep_add ep_neg ep_sub_int Atom termU Cx lat lat_add qf qf_neg qf_add_left qf_add_right qf_sub_right
  qf_smul_left qf_smul_right a0 m0 kk qf_m0_int exists_period transH)
open scoped Classical Real

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Conjugation.** -/
theorem IsCh.conj {g H : ℕ} {F : X → ℂ} (hF : IsCh g H F) : IsCh g H fun v => (starRingEnd ℂ) (F v) := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  refine ⟨ι, hι, -B, -b, V, a.conj, ha.conj, fun x y => ?_, fun v => ?_⟩
  · show -(B x y) = -(B y x)
    rw [hB]
  · have hterm : ∀ n, (starRingEnd ℂ) (termU a.χ a.C (V v) n) = termU a.conj.χ a.conj.C (V v) n := by
      intro n
      unfold termU
      rw [map_mul, ep_neg]
      show _ = (starRingEnd ℂ) (a.χ (V v - lat n)) * ep (qf (-a.C) (V v) (V v - lat n))
      rw [qf_neg]
    show (starRingEnd ℂ) (F v) = (starRingEnd ℂ) a.c * mchart (-B) (-b) V a.conj.C a.conj.χ v
    rw [he v]
    unfold mchart
    rw [map_mul, map_mul, ep_neg, Complex.conj_tsum, tsum_congr hterm]
    show (starRingEnd ℂ) a.c * (ep (-(B v v + b v)) * _) = (starRingEnd ℂ) a.c * (ep (-(B v v) + -(b v)) * _)
    rw [neg_add]

/-- **Linear changes of the argument.**  Only `B`, `b` and `V` change; they are unrestricted. -/
theorem IsCh.comp_linear {g H : ℕ} {F : X → ℂ} (hF : IsCh g H F) (A : Y →ₗ[ℝ] X) : IsCh g H fun v => F (A v) := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  exact ⟨ι, hι, B.compl₁₂ A A, b.comp A, V.comp A, a, ha, fun x y => hB (A x) (A y), fun v => he (A v)⟩

/-- The complexity of a translate; it is quasipolynomial in `H`. -/
def transM (H : ℕ) : ℕ := transH ⌊Real.log H⌋₊ (H ^ ⌊Real.log H⌋₊ ^ 2) H

/-- **Translation.** -/
theorem IsCh.translate {g H : ℕ} (hg : 1 ≤ g) {F : X → ℂ} (hF : IsCh g H F) (h : X) :
    IsCh g (transM H) fun v => F (v + h) := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period ha.height
  -- the atom with horizontal vector `V h`, translated by `1`
  obtain ⟨a', ha'⟩ : ∃ a' : Atom ι, a' = { a with θ := V h } := ⟨_, rfl⟩
  have hχ' : a'.χ = a.χ := by rw [ha']
  have hC' : a'.C = a.C := by rw [ha']
  have hθ' : a'.θ = V h := by rw [ha']
  have hcx : Cx g H a' := by
    rw [ha']
    exact ⟨ha.base, ha.dim, ha.height, ha.supp, ha.gev, ha.unit⟩
  have ht := hcx.translate hg hP 1
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = a0 a' 1 P := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = m0 a' 1 P := ⟨_, rfl⟩
  have hVh : V h = M0 + A0 := by
    funext i
    rw [hA0, hM0]
    show V h i = m0 a' 1 P i + (a'.θ i * 1 - m0 a' 1 P i)
    rw [hθ']
    ring
  have hMl : M0 = lat fun i => (P : ℤ) * kk a' 1 P i := by
    funext i
    rw [hM0]
    show (P : ℝ) * (kk a' 1 P i : ℝ) = (((P : ℤ) * kk a' 1 P i : ℤ) : ℝ)
    push_cast
    rfl
  -- one summand, after the reindexing `n = n' + P k`
  have hterm : ∀ (u : ι → ℝ) (n : ι → ℤ), termU a.χ a.C (u + M0 + A0) (n + fun i => (P : ℤ) * kk a' 1 P i) =
      termU (a'.translate 1 P).χ a.C u n * (ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0)) := by
    intro u n
    have e1 : u + M0 + A0 - lat (n + fun i => (P : ℤ) * kk a' 1 P i) = (u - lat n) + A0 := by
      rw [lat_add, ← hMl]
      abel
    obtain ⟨z, hz⟩ : ∃ z : ℤ, qf a.C M0 (lat n) = z := by
      have h1 := qf_m0_int (a := a') (h := 1) (P := P) (by rw [hC']; exact hPC) n
      rwa [hC', ← hM0] at h1
    have e2 : qf a.C (u + M0 + A0) ((u - lat n) + A0) =
        qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0 + qf a.C A0 ((u - lat n) + A0) - (z : ℝ) := by
      rw [← hz]
      simp only [qf_add_left, qf_add_right, qf_sub_right]
      ring
    have e3 : (a'.translate 1 P).χ (u - lat n) = a.χ (u - lat n + A0) * ep (qf a.C A0 (u - lat n + A0)) := by
      show a'.χ (u - lat n + a0 a' 1 P) * ep (qf a'.C (a0 a' 1 P) (u - lat n + a0 a' 1 P)) = _
      rw [hχ', hC', ← hA0]
    unfold termU
    rw [e1, e2, e3, ep_sub_int,
      ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0) (qf a.C A0 ((u - lat n) + A0)),
      ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u)) (qf a.C M0 A0),
      ep_add (qf a.C u (u - lat n)) (qf a.C u A0 + qf a.C M0 u)]
    ring
  have hsum : ∀ v, ∑' n, termU a.χ a.C (V (v + h)) n =
      (∑' n, termU (a'.translate 1 P).χ a.C (V v) n) * (ep (qf a.C (V v) A0 + qf a.C M0 (V v)) * ep (qf a.C M0 A0)) := by
    intro v
    have e1 : V (v + h) = V v + M0 + A0 := by rw [map_add, hVh, add_assoc]
    rw [e1, ← Equiv.tsum_eq (Equiv.addRight fun i => (P : ℤ) * kk a' 1 P i) (termU a.χ a.C (V v + M0 + A0)), ← tsum_mul_right]
    exact tsum_congr fun n => hterm (V v) n
  -- the new linear phase
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => qf a.C x A0 + qf a.C M0 x
      map_add' := fun x y => by
        show qf a.C (x + y) A0 + qf a.C M0 (x + y) = qf a.C x A0 + qf a.C M0 x + (qf a.C y A0 + qf a.C M0 y)
        rw [qf_add_left, qf_add_right]
        ring
      map_smul' := fun t x => by
        have e : t • x = fun i => x i * t := funext fun i => mul_comm t (x i)
        show qf a.C (t • x) A0 + qf a.C M0 (t • x) = t * (qf a.C x A0 + qf a.C M0 x)
        rw [e, qf_smul_left, qf_smul_right]
        ring }
  -- the complexity bound does not depend on `h`
  have hbd : transH (Fintype.card ι) P H ≤ transM H := by
    have hd : Fintype.card ι ≤ ⌊Real.log H⌋₊ := Nat.le_floor ha.dim
    have hH0 : 0 < H := lt_of_lt_of_le two_pos ha.base
    have hP' : P ≤ H ^ ⌊Real.log H⌋₊ ^ 2 := by
      refine hPH.trans (Nat.pow_le_pow_right hH0 ?_)
      rw [Fintype.card_prod, sq]
      exact Nat.mul_le_mul hd hd
    unfold transM transH
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) hP')) _)) hP'
  have hcx' : Cx g (transM H) { a'.translate 1 P with C := a.C, c := a.c * ep (B h h + b h + qf a.C M0 A0) } := by
    refine Cx.mono hbd ⟨ht.base, ht.dim, ?_, ht.supp, ht.gev, ?_⟩
    · have h1 := ht.height
      rwa [show (a'.translate 1 P).C = a.C from hC'] at h1
    · show ‖a.c * ep _‖ = 1
      rw [norm_mul, ep_norm, ha.unit, mul_one]
  refine ⟨ι, hι, B, b + (2 : ℝ) • B h + L.comp V, V, _, hcx', hB, fun v => ?_⟩
  show F (v + h) = a.c * ep (B h h + b h + qf a.C M0 A0) *
    (ep (B v v + (b v + 2 * B h v + (qf a.C (V v) A0 + qf a.C M0 (V v)))) *
      ∑' n, termU (a'.translate 1 P).χ a.C (V v) n)
  rw [he (v + h)]
  unfold mchart
  have h1 : B (v + h) (v + h) + b (v + h) = (B v v + b v + 2 * B h v) + (B h h + b h) := by
    rw [map_add B, map_add b]
    simp only [LinearMap.add_apply, map_add]
    rw [hB v h]
    ring
  have h2 : B v v + (b v + 2 * B h v + (qf a.C (V v) A0 + qf a.C M0 (V v))) =
      (B v v + b v + 2 * B h v) + (qf a.C (V v) A0 + qf a.C M0 (V v)) := by ring
  rw [hsum, h1, h2, ep_add (B v v + b v + 2 * B h v) (B h h + b h), ep_add (B h h + b h) (qf a.C M0 A0),
    ep_add (B v v + b v + 2 * B h v) (qf a.C (V v) A0 + qf a.C M0 (V v))]
  ring

/-- **Lemma 4.2 for multivariable charts**: conjugation, products, affine changes of the argument. -/
theorem lemma_4_2_multivariable {g H K : ℕ} (hg : 1 ≤ g) {F G : X → ℂ} (hF : IsCh g H F) (hG : IsCh g K G) :
    (IsCh g H fun v => (starRingEnd ℂ) (F v)) ∧ (IsCh g (4 * H * K) fun v => F v * G v) ∧
      ∀ (A : Y →ₗ[ℝ] X) (h : X), IsCh g (transM H) fun v => F (A v + h) :=
  ⟨hF.conj, hF.mul hg hG, fun A h => (hF.translate hg h).comp_linear A⟩

end

end TrilinearHilbert.Manuscript.Bands

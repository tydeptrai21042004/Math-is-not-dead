/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.LeafUses

/-!
# Section 8: the sum over the leaves

## Contents

1. The sum over the leaves of an attempt
2. The numerical conditions for the leaves of an attempt
3. One attempt
4. The small overhead of Section 10.3
-/

/-!
# The sum over the leaves of an attempt

* `leafE` — the estimate of the visible or of the invisible uses of one leaf outside stopped cells;
* `total_eq` — formula (14) at a cell of the attempt as a sum over the leaves and the two kinds of uses;
* **`leafE_of`**, `leafE_none` — the estimate of a leaf from those of its visible and invisible uses, and the case without main columns;
* **`att_sum`** — the active form of an attempt outside stopped cells, from the estimates of the leaves: the cells of small depth are estimated trivially,
  and the error of Proposition 6.8 is added.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg srch)
open TagGraph (TagT)
open Near (dpt ph gsm)
open Sec6 (Ky Vy Vx TreeP ret dL nV)
open Sec7 (Grow cB)
open Sec10 (SegSet wo wT dw rl Hs actF depth_le dw_add wo_length)
open scoped Classical ENNReal

noncomputable section

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- The cell sum of the visible (`o` true) or invisible uses of a leaf. -/
def leafZ (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N Kb : ℕ) (Sd : Finset ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (o : Bool) : GridCell → ℂ :=
  gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd o)) fun g I => fourLinearLocalForm (L.scale I.1) (w I)
    fun k => ph (vA Gr N (nb d1 m₀ K) lf θ pk k g (dpt Q I))

/-- **The estimate of one leaf**: averages which represent the leaf, and for both kinds of uses a bound `B` outside stopped cells of length `a |Q|`,
for every set `T` of cells. -/
def leafE (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N Kb : ℕ) (Sd : Finset ℕ) (ηm : ℝ≥0∞) (a : ℝ) (B : ℝ≥0∞) (lf : Leaf) : Prop :=
  ∃ (𝒜 : Fin 4 → Type) (_ : ∀ i, Fintype (𝒜 i)) (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ),
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) ∧
    (∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) ∧
    ∀ (o : Bool) (T : Finset GridCell), ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ a * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min ηm ‖leafZ Gr N Kb Sd lf θ pk o I‖ₑ ≤ B

/-- **The two kinds of uses give the estimate of the leaf.**  `hv` is the conclusion of `att_vis`, `hi` that of `att_inv`. -/
theorem leafE_of {Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))} {N Kb : ℕ} {Sd : Finset ℕ}
    {ηm B : ℝ≥0∞} {a : ℝ} {lf : Leaf} {𝒜 : Fin 4 → Type} [i𝒜 : ∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ}
    (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P)
    (h3 : ∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x)
    (hv : ∀ T ⊆ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd true)), ∃ St : Finset GridCell,
      (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ a * L.scale Q.1 ∧
        ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min ηm ‖leafZ Gr N Kb Sd lf θ pk true I‖ₑ ≤ B)
    {pe : ℝ} {Pw : ℝ≥0∞} (hq : 0 < pe) (hq1 : pe ≤ 1) (hi : ∃ 𝒞 : Finset GridCell, ∑ J ∈ 𝒞, ENNReal.ofReal (L.scale J.1) ≤ ENNReal.ofReal (a * L.scale Q.1) ∧
      Near.Spl L 𝒞 (univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd false))) pe (leafZ Gr N Kb Sd lf θ pk false) 0 Pw)
    (ha : 0 ≤ a) (ha1 : a < 1) (hB : ηm ^ (1 - pe) * Pw ≤ B) : leafE Gr N Kb Sd ηm a B lf := by
  refine ⟨𝒜, i𝒜, θ, pk, h1, h3, fun o T => ?_⟩
  cases o with
  | true =>
    obtain ⟨St, k1, k2, k3⟩ := hv (T ∩ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd true))) inter_subset_right
    exact ⟨St, k1, k2, stop_all T St k3⟩
  | false =>
    obtain ⟨𝒞, c1, c2⟩ := hi
    obtain ⟨St, k1, k2, k3⟩ := spl_stop hq hq1 c2 (fun I hI => by
      obtain ⟨g, _, hg⟩ := mem_biUnion.1 hI
      exact use_below g I hg) c1 ha ha1 (T ∩ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd false))) inter_subset_right
    refine ⟨St, k1, k2, stop_all T St (k3.trans ?_)⟩
    rw [zero_add]
    exact hB

set_option maxHeartbeats 2000000 in
/-- **An attempt without main columns** has no uses. -/
theorem leafE_none {Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))} {N Kb : ℕ} {Sd : Finset ℕ} (hN : ∀ s ∈ Sd, s ≤ N)
    (hg : ¬ Nonempty (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N))) (hP : 0 < P) {ηm B : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (lf : Leaf) :
    leafE Gr N Kb Sd ηm a B lf := by
  choose 𝒜 i𝒜 θ pk h1 _ h3 using fun i : Fin 4 => Sec7.pads_ex hP ((lf.wd i).length + 1)
  refine ⟨𝒜, i𝒜, θ, pk, h1, fun i Pr w' hw' x => h3 i Pr w' hw' x, fun o T => ⟨∅, fun J hJ => absurd hJ (notMem_empty J), ?_, ?_⟩⟩
  · rw [sum_empty]
    exact mul_nonneg ha (L.scale_pos Q.1).le
  · refine le_trans (le_of_eq (sum_eq_zero fun I _ => ?_)) bot_le
    have h0 : leafZ Gr N Kb Sd lf θ pk o I = 0 := by
      refine sum_eq_zero fun g _ => if_neg fun hI => hg ?_
      obtain ⟨s, hsS, c, _, hA, _⟩ := mem_useC.1 hI
      exact gd_ex (cat := cat) (hN s hsS) hA.2.1
    rw [h0, enorm_zero, min_eq_right zero_le, mul_zero]

set_option maxHeartbeats 2000000 in
/-- **The active form of an attempt**, from the estimates of its leaves.  `St₀` are the stopped cells of `attempt_loc`. -/
theorem att_sum (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀) (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q)
    (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (hbad : ∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u)
    -- the conclusions of `attempt_loc`
    {St₀ : Finset GridCell} {a₀ ex : ℝ} (hSt : ∀ J ∈ St₀, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) (hSt' : ∑ J ∈ St₀, L.scale J.1 ≤ a₀ * L.scale Q.1)
    (hret : ∀ I ∈ S, (¬ ∃ J ∈ St₀, cellInterval L I ⊆ cellInterval L J) → wo L Q I ∈ ret (wT L S Q) 𝒟) {n : ℕ}
    (herr : ∑ I ∈ S.filter (fun I => ¬ ∃ J ∈ St₀, cellInterval L I ⊆ cellInterval L J), L.scale I.1 * ‖actF L V w σ f G M M' L₂ L₃ K p I -
      (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I))‖ ≤ ex * L.scale Q.1)
    -- the depths
    {N Kb : ℕ} {Sd : Finset ℕ} (hSd : ∀ I ∈ S, 4 * Kb ≤ dw Q I → dw Q I ∈ Sd) (hN : ∀ s ∈ Sd, s ≤ N)
    -- the leaves
    {ηm B : ℝ≥0∞} {a : ℝ} (hL : ∀ lf ∈ srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => []), leafE Gr N Kb Sd ηm a B lf) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (a₀ + ((srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => [])).length * 2 : ℕ) * a) * L.scale Q.1 ∧
      ∑ I ∈ offS L S St, ENNReal.ofReal (L.scale I.1) * min ηm ‖actF L V w σ f G M M' L₂ L₃ K p I‖ₑ ≤
        ((srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => [])).length * 2 : ℕ) * B + ENNReal.ofReal (ex * L.scale Q.1) +
          (4 * Kb : ℕ) * ηm * ENNReal.ofReal (L.scale Q.1) := by
  obtain ⟨Lf, hLf⟩ : ∃ Lf, Lf = srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => []) := ⟨_, rfl⟩
  rw [← hLf] at hL ⊢
  choose 𝒜 i𝒜 θ pk h1 h3 hE using fun i : Fin Lf.length => hL Lf[i.1] (List.getElem_mem i.2)
  -- the deep cells
  obtain ⟨T, hT⟩ : ∃ T, T = S.filter fun I => 4 * Kb ≤ dw Q I := ⟨_, rfl⟩
  have hTS : T ⊆ S := by
    rw [hT]
    exact filter_subset _ _
  have hoff : ∀ I ∈ offS L T St₀, I ∈ S ∧ dw Q I ∈ Sd ∧ wo L Q I ∈ ret (wT L S Q) 𝒟 := by
    intro I hI
    obtain ⟨g1, g2⟩ := mem_filter.1 hI
    have g3 := g1
    rw [hT] at g3
    obtain ⟨g4, g5⟩ := mem_filter.1 g3
    exact ⟨g4, hSd I g4 g5, hret I g4 g2⟩
  -- formula (14) at a cell
  have htot : ∀ I ∈ offS L T St₀, (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I)) =
      ∑ q : Fin Lf.length × Bool, leafZ Gr N Kb Sd Lf[q.1.1] (θ q.1) (pk q.1) q.2 I := by
    intro I hI
    obtain ⟨g1, g2, g3⟩ := hoff I hI
    have e1 : (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I)) =
        (Lf.map fun lf => (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).part (wo L Q I) (cat (wo L Q I)) lf).sum := by
      rw [hLf]
      rfl
    rw [e1, ← Fin.sum_univ_fun_getElem, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have e2 := part_eq (hs := hs) (hd := hd) (p := p) (X₁ := X₁) (X₂ := X₂) (𝒟 := 𝒟) hc0 hC0 hQ hSS hSQ Gr hbad g1 g3 (hN _ g2) Lf[i.1] (h1 i) (h3 i)
    have hdp : dpt Q I = dw Q I := rfl
    have hz : ∀ Γ : Sec7.Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) Lf[i.1].col, fourLinearLocalForm (L.scale I.1) (w I) (fun s => ph (vA Gr N (nb d1 m₀ K) Lf[i.1] (θ i) (pk i) s Γ (dw Q I))) =
        (fun (g : Sec7.Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) Lf[i.1].col) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) fun k => ph (vA Gr N (nb d1 m₀ K) Lf[i.1] (θ i) (pk i) k g (dpt Q I))) Γ I := fun _ => by
      beta_reduce
      rw [hdp]
    rw [Fintype.sum_bool]
    refine e2.trans ((sum_congr rfl fun Γ _ => hz Γ).trans ?_)
    exact part_split (hs := hs) (hd := hd) (p := p) (X₁ := X₁) (X₂ := X₂) (𝒟 := 𝒟) (cat := cat) (P := P) (Hed := Hed) (Kd := Kd) (S := S)
      (N := N) (b' := nb d1 m₀ K) (Kb := Kb) (lf := Lf[i.1]) (hSQ I g1) g2
      (fun (g : Sec7.Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) Lf[i.1].col) (I : GridCell) =>
        fourLinearLocalForm (L.scale I.1) (w I) fun k => ph (vA Gr N (nb d1 m₀ K) Lf[i.1] (θ i) (pk i) k g (dpt Q I)))
  -- the error of Proposition 6.8
  have her : ∑ I ∈ offS L T St₀, ENNReal.ofReal (L.scale I.1) * ‖actF L V w σ f G M M' L₂ L₃ K p I -
      (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I))‖ₑ ≤ ENNReal.ofReal (ex * L.scale Q.1) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal herr)
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _)]
    refine le_trans (sum_le_sum fun I _ => ?_) (sum_le_sum_of_subset (filter_subset_filter _ hTS))
    rw [ENNReal.ofReal_mul (L.scale_pos I.1).le, ofReal_norm]
  obtain ⟨St, k0, k1, k2, k3⟩ := leaves_sum (univ : Finset (Fin Lf.length × Bool)) (T := T) (Z := actF L V w σ f G M M' L₂ L₃ K p)
    (er := fun I => actF L V w σ f G M M' L₂ L₃ K p I - (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I)))
    (z := fun q => leafZ Gr N Kb Sd Lf[q.1.1] (θ q.1) (pk q.1) q.2) (η := ηm) (B := fun _ => B) hSt hSt' (fun I hI => by
      rw [← htot I hI]
      exact (add_sub_cancel _ _).symm) her fun q _ => hE q.1 q.2 (offS L T St₀)
  have hcard : (univ : Finset (Fin Lf.length × Bool)).card = Lf.length * 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hcard] at k2
  rw [sum_const, hcard, nsmul_eq_mul] at k3
  refine ⟨St, k1, k2, ?_⟩
  -- the deep and the shallow cells
  rw [← sum_filter_add_sum_filter_not (offS L S St) fun I => 4 * Kb ≤ dw Q I]
  refine add_le_add (le_trans (sum_le_sum_of_subset fun I hI => ?_) k3) ?_
  · obtain ⟨g1, g2⟩ := mem_filter.1 hI
    obtain ⟨g3, g4⟩ := mem_filter.1 g1
    refine mem_filter.2 ⟨?_, g4⟩
    rw [hT]
    exact mem_filter.2 ⟨g3, g2⟩
  · refine shallow (Q := Q) (n := 4 * Kb) (fun I hI => hSQ I (mem_filter.1 (mem_filter.1 hI).1).1) (fun I hI => ?_) _ ηm
    obtain ⟨g1, g2⟩ := mem_filter.1 hI
    have g3 := dw_add (depth_le (hSQ I (mem_filter.1 g1).1))
    have g4 : dw Q I < 4 * Kb := not_le.1 g2
    omega

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The numerical conditions for the leaves of an attempt

* `LPar` — the free parameters in the estimate of one leaf;
* `LeafNum` — all numerical conditions of `att_vis` and `att_inv`, without the length of the root cell;
* **`att_leafE`** — the estimate of a leaf from `att_data`, `att_vis`, `att_inv` under these conditions.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget srch jj)
open Side (Cu SideC nst Sepd)
open TagGraph (TagT)
open TagPath (pathH)
open LocalFit (ca cr cr_pos)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok Spl L72 nb19 cost3 bx4 pb gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL dM nV pM)
open Sec7 (emt Grow lnn Gz Gc Czg CrtZ AcZ cB bG wG msk Crt srcG Lw)
open Chart (Atom facC)
open Separate (IsRes)
open Sec10 (SegSet wo wT dw wW rl Hs Ys)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

/-- The free parameters in the estimate of a leaf. -/
structure LPar where
  τ : ℝ
  ε : ℝ
  θ : ℝ
  t : ℝ
  Ac : ℝ
  Cp : ℝ
  m : ℝ
  mo : ℝ
  Dd : ℕ
  Kt : ℕ
  A₃ : ℕ
  nc : ℕ
  nl : ℕ
  E : ℝ≥0
  Mn : ℝ≥0
  tp : ℝ≥0
  Ab : ℝ≥0∞
  Pw : ℝ≥0∞

/-- The square of the amplitude bound of the frozen outputs. -/
def mSq (bd : LBud) (Dm : ℕ) (WΦ α₀ : ℝ) : ℝ := 3 * (bd.Θ ^ 2 * bd.Φ + 4 * MSrc.azB Dm WΦ bd + bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)

/-- The bound for the amplitudes at the active cells. -/
def aTop (pI : Inp) (bd : LBud) (Dm : ℕ) (WΦ α₀ : ℝ) : ℝ := aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)

/-- **The numerical conditions for one leaf.**  `Bc, Bh` are the bounds of the two catalogues, `X` is the accuracy of the attempt, `a` bounds the
relative length of the stopped cells and `B` is the bound per unit length. -/
structure LeafNum (C₁ C₂ Cres c0 C0 pe q : ℝ) (Cq : ℝ≥0∞) (K m₀ N₁ P Ls : ℕ) (η X τ₂ Bc Bh : ℝ) (pI : Inp) (bd : LBud) (Dm Mt : ℕ) (κ α₀ : ℝ) (Df : ℕ)
    (δc WΦ : ℝ) (lf : Leaf) (o : LPar) (a ηm : ℝ) (B : ℝ≥0∞) : Prop where
  res : Cres * ((pI.dm : ℝ) + 1) ^ 2 ≤ pI.cr
  bβ : Real.sqrt (Dm * WΦ * MSrc.azB Dm WΦ bd) * Df ≤ bd.Bβ
  bβ0 : 0 ≤ bd.Bβ
  nt : bd.NG * pI.D ≤ bd.NT
  τ0 : 0 < o.τ
  ε0 : 0 < o.ε
  thr : 32 * ((8 * (pI.κ ^ 2 * (pI.D * pI.W)) + pI.e₀) * bd.Bβ ^ 2) ≤ o.τ ^ 2
  sup : mSq bd Dm WΦ α₀ ≤ o.m
  m16 : 16 ≤ o.mo
  mo1 : o.mo ≤ o.m
  moE : o.t * eBa pI bd Dm WΦ δc κ Mt K ≤ o.mo
  mA : 4 * Real.sqrt o.m ≤ o.Ac
  aA : aTop pI bd Dm WΦ α₀ ≤ o.Ac
  top : cTop pI bd o.τ o.Ac o.ε ≤ o.Cp
  sq : 16 * (o.t * eBa pI bd Dm WΦ δc κ Mt K) ≤ o.Cp
  Cp1 : 1 ≤ o.Cp
  dd : (bd.NT : ℝ) ≤ tw (2 * o.Dd)
  θ0 : 0 < o.θ
  θ1 : o.θ ≤ 1 / 240
  kt : 1 ≤ o.Kt
  e0 : 0 < eBa pI bd Dm WΦ δc κ Mt K
  i0 : 0 < eIa pI.K bd K
  t0 : 0 < o.t
  a1 : a < 1
  len : 4 * o.ε + (20 / o.t + 6 * o.nl / o.tp) ≤ a
  cfg : nst (Nat.clog 2 pI.K) (Nat.clog 2 (5 * pI.K)) ≤ o.nc
  E0 : o.E ≠ 0
  Mn1 : 1 ≤ o.Mn
  tp1 : 1 ≤ o.tp
  En : ∀ β, o.nc * (o.nc * nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K)) ≤ ((P : ℝ≥0) : ℝ) * o.E
  Ee : o.nc * (o.nc * eEa pI bd Dm WΦ δc κ Mt K) ≤ o.E
  mu : (o.nc : ℝ) * (o.nc * (Mt : ℝ)) ≤ o.Mn
  nl : ∀ β, 7 * Fintype.card (JJ Ls lf (slb β)) + 3 * (Fintype.card (TT lf (slb β)) * 2) ≤ o.nl
  nl3 : 3 ≤ o.nl
  ab : ∀ β, Fintype.card (JJ Ls lf (slb β)) * nb19 q c0 C0 pI.K N₁ Cq (ENNReal.ofReal 4) (P : ℝ≥0) o.E o.Mn o.tp +
      (ENNReal.ofReal (epsC lf (slb β) P (Real.exp (-X)) τ₂ Bc Bh (Ys m₀ K)) + Fintype.card (TT lf (slb β)) * ENNReal.ofReal η) *
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K) * ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) ^ (1 / 2 : ℝ) ≤ o.Ab
  pw : ∀ β, Fintype.card (JJ Ls lf (slb β)) * cost3 pe o.tp (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
          ((ENNReal.ofReal 4 + pI.K) * ENNReal.ofReal (bdC bd.D (lnn lf (slb β)) pI.K P)) +
      (Fintype.card (TT lf (slb β)) * 2) * cost3 pe o.tp (ENNReal.ofReal (kernelBound C0) * 4 ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal K) ≤ o.Pw
  pw3 : cost3 pe o.tp (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal o.mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
      (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) ≤ o.Pw
  fin : ENNReal.ofReal (b4 pI C₁ C0 o.θ ηm o.Cp o.τ o.Ac (aTop pI bd Dm WΦ α₀) bd.Bβ o.Kt o.Dd Mt) +
      4 * ENNReal.ofReal (b3 pI C₂ C0 o.θ ηm o.Cp o.τ o.Ac (4 * Real.sqrt o.m) (aTop pI bd Dm WΦ α₀) bd.Bβ o.A₃ o.Dd Mt) +
      (6 * o.Ab + ENNReal.ofReal ηm ^ (1 - pe) * (6 * o.Pw + 11 * cost3 pe (ENNReal.ofReal o.t) (ENNReal.ofReal (kernelBound C0) *
        ENNReal.ofReal o.mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
          (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)))) ≤ B
  inv : ENNReal.ofReal ηm ^ (1 - pe) * cost3 pe (ENNReal.ofReal o.t) (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal o.mo ^ (1 / 2 : ℝ))
      (ENNReal.ofReal (eIa pI.K bd K)) (ENNReal.ofReal (eIa pI.K bd K)) (ENNReal.ofReal (eIa pI.K bd K)) ≤ B

section Attempt

/-- `n (w / t) = (n w) / t` between the two number systems. -/
theorem len_cast (n : ℕ) (w : ℝ) {t : ℝ≥0} (ht : 1 ≤ t) : 6 * ((n : ℝ≥0∞) * (ENNReal.ofReal w / t)) = ENNReal.ofReal (6 * n / t * w) := by
  have t0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (NNReal.coe_le_coe.2 ht)
  have e1 : 6 * (n : ℝ) / t * w = 6 * ((n : ℝ) * (w / t)) := by ring
  have h6 : (0 : ℝ) ≤ 6 := by norm_num
  rw [e1, ENNReal.ofReal_mul h6, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_div_of_pos t0, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

/-- **The estimate of one leaf of an attempt.**  The parameters of the modes and of the budgets are fixed first; the numerical conditions have to hold for
all values of the quantities which `att_data` produces. -/
theorem att_leafE (Dk : ℝ) (K₀ Kn : ℕ) : ∃ (C₁ C₂ Cres : ℝ) (Kh : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ c₀ c : ℕ, c₀ ≤ c → ∃ C : ℕ, c ≤ C ∧
    ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))} (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    0 < c0 → 1 ≤ C0 → 1 ≤ K → 2 ≤ P →
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) →
    -- the conditions of the attempt
    (∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) →
    ∀ {Hm : ℝ} {Mz Nv : ℕ} {Dn n₀ Z₀ X : ℝ}, Hm ≤ (atT P Hed Kd hs Q hd).Hm → 0 < Dn →
    (∀ i : Fin 4, ¬ rl p i → (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5 (3 * Hs m₀ K) Mz Nv Dk Dn n₀ Z₀ Hm) →
    Budget K₀ X ((dL d1 (Hs m₀ K)) ^ 30) P (3 * Hs m₀ K) Mz Nv Dn n₀ Z₀ → ∀ {nn : ℕ → ℝ} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn ((dL d1 (Hs m₀ K)) ^ 30 + 4) →
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m₀ K) Nv Dk Dn n₀ X Kn nn cat τ₂ → Vy (3 * Hs m₀ K) →
    -- the catalogue and the heights, as in `att_src`
    (∀ u, ∀ c ∈ cat u, IsRes c.res) → ∀ {ν : ℝ}, (∀ u, ((cat u).length : ℝ) ≤ ν) → 3 * Hs m₀ K ≤ Hed → 1 ≤ Hed →
    Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) ≤ Kd → ∀ {Ht : ℕ} {y : ℝ}, 0 ≤ y → 1 ≤ Ht → 3 * Hs m₀ K ≤ Ht →
    (∀ v : Vy (3 * Hs m₀ K), facC v.1.1 (3 * Hs m₀ K) 2 ≤ Ht) →
    pathH (Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K)))) ((Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) + 2) * dM (Hs m₀ K)) Hed ≤ Ht →
    (Ht : ℝ) ≤ qp c₀ y → ((dM (Hs m₀ K) + dM (Hs m₀ K) : ℕ) : ℝ) ≤ pol c₀ y → max (Real.exp K) 1 ≤ qp c₀ y → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ qp c₀ y →
    -- the leaf
    ∀ {u₀ : Fin 4} {lf : Leaf}, lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) 1 ((dL d1 (Hs m₀ K)) ^ 30) u₀ none (fun _ => []) →
    -- the parameters of the modes and of the budgets
    ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ qp c y → ∀ {Mm : ℝ} {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ}, 1 ≤ Mm → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ Mm →
    dM (Hs m₀ K) + dM (Hs m₀ K) ≤ dq → 0 ≤ cr → 0 < e₀ → 0 < κ₀ → 1 ≤ (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K →
    ∀ {N Qn Nc : ℕ} {bd : LBud}, (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → 2 ≤ bd.D → cB 5 (Hs m₀ K) + 1 ≤ bd.D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ bd.D → max (Real.exp K) 1 ≤ bd.D → (∀ i, (lf.wd i).length + 1 ≤ bd.m) → bd.Θ = 2 → bd.Φ = 1 → bd.ρ = 2 →
    ∀ {M₀ : ℝ}, (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc (nb d1 m₀ K) lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    4 * M₀ ≤ bd.NG → ∀ {Sd : Finset ℕ} {nB : ℕ}, (∀ s ∈ Sd, 4 * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ s) →
    (∀ s ∈ Sd, s < (nB + 4) * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K) → (∀ s ∈ Sd, s ≤ N) → nB * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ N →
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Q) (L.scale Q.1), ∑ g, (Sd.filter fun s =>
      acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true g s (gi (cellLeft L Q) (L.scale Q.1) s x)).card ≤ Mt) →
    -- the numerical conditions
    ∀ {pe q : ℝ} {Cq : ℝ≥0∞}, L72 q c0 C0 4 Cq → 2 / 3 ≤ pe → pe ≤ 1 → ∀ {a ηm : ℝ} {B : ℝ≥0∞}, 0 < ηm →
    (∀ (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ), 0 ≤ δc → δc ≤ 1 / κ → |α₀| ≤ 1 → (Df : ℝ) ≤ qp C y → 0 ≤ WΦ → WΦ ≤ qp (c₀ + c₀) y →
      ∃ o : LPar, LeafNum C₁ C₂ Cres c0 C0 pe q Cq K m₀ N₁ P ((dL d1 (Hs m₀ K)) ^ 30) η X τ₂ (√(Dn * nn ((dL d1 (Hs m₀ K)) ^ 30 + 4))) (√(Dn * qp Kh X))
        (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) bd (4 * Hs m₀ K + ⌊ν⌋₊) Mt κ α₀ Df δc WΦ lf o a ηm B) →
    leafE Gr N (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd (ENNReal.ofReal ηm) a (B * ENNReal.ofReal (L.scale Q.1)) lf := by
  obtain ⟨C₁, C₂, Cres, Kh, hC₁, hC₂, hCr, hvis⟩ := att_vis Dk K₀ Kn
  refine ⟨C₁, C₂, Cres, Kh, hC₁, hC₂, hCr, fun c₀ c hcc => ?_⟩
  obtain ⟨C, hC, hdat⟩ := att_data c₀ c hcc
  refine ⟨C, hC, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat Gr hc0 hC0 hK hP hQ hGQ hSS hSQ hbad Hm Mz Nv Dn n₀ Z₀ X hHm hDn hOk
    hBud nn τ₂ hτ₂ hnn hMcl v₀ hR ν hν hHed hH1 hKd Ht y hy g1 g2 g3 g4 g5 g6 g7 g8 u₀ lf hlf κ hκ hκ' Mm dq I₀ cr e₀ U₀ κ₀ hMm hDMm hdq r0 r1 r2 hKb N Qn Nc bd hQn hNc
    b2 b3' b4' b5 b6 bΘ bΦ bρ M₀ hsep hNG Sd nB S1 S2 S3 S4 Mt hMt pe q Cq h72 hpe hpe1 a ηm B hη hnum
  have hw : 0 < L.scale Q.1 := L.scale_pos Q.1
  have hP0 : 0 < P := by omega
  -- the averages
  choose 𝒜 i𝒜 θ pk h1 h2 h3 using fun i : Fin 4 => Sec7.pads_ex hP0 ((lf.wd i).length + 1)
  -- the size of the stopped cells is nonnegative
  obtain ⟨o', ho'⟩ := hnum 0 0 0 0 le_rfl (div_nonneg one_pos.le (one_pos.le.trans hκ)) (by rw [abs_zero]; exact one_pos.le) (by
    rw [Nat.cast_zero]
    exact (Quasi.qp_pos _ _).le) le_rfl (Quasi.qp_pos _ _).le
  have ha : 0 ≤ a := by
    refine le_trans ?_ ho'.len
    have k1 := ho'.ε0
    have k2 := ho'.t0
    have k3 : (0 : ℝ) ≤ o'.tp := o'.tp.coe_nonneg
    positivity
  by_cases hg : Nonempty (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N))
  swap
  · exact leafE_none S3 hg hP0 ha lf
  obtain ⟨i₀⟩ := hg
  obtain ⟨at₁, ρ, gau, ex, α₀, Df, δc, WΦ, H, q0, q1, q2, q3, q4, q5, hL, hO⟩ := hdat hs hd p X₁ X₂ 𝒟 Gr hQ hGQ hSS hSQ hP0 hR hν hHed hH1 hKd hy g1 g2 g3 g4 g5 g6
    g7 g8 (lf := lf) (θ := θ) (pk := pk) h1 h2 hκ hκ' (I₀ := I₀) (U₀ := U₀) hMm hDMm hdq r0 r1 r2 (N := N) (b' := nb d1 m₀ K) hQn hNc b2 b3' b4' b5 b6 bΘ bΦ hsep hNG S1 S4 i₀
  obtain ⟨o, ho⟩ := hnum α₀ Df δc WΦ q0 q1 q2 q3 q4 q5
  have hsep' : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc (nb d1 m₀ K) lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀ := by
    intro i
    obtain ⟨Sep, BΦ, W', τ, h⟩ := hsep i
    exact ⟨Sep, BΦ, W', τ, M₀, h⟩
  have tp0 : (0 : ℝ) < o.tp := lt_of_lt_of_le one_pos (NNReal.coe_le_coe.2 ho.tp1)
  have e0 : 0 ≤ 6 * (o.nl : ℝ) / o.tp := by positivity
  have ht0 := ho.t0
  have h19 : 0 ≤ 20 / o.t := by positivity
  have hε0 := ho.ε0
  -- the visible uses
  have hv := hvis hs hd p X₁ X₂ 𝒟 hQ hGQ hSS hSQ Gr hbad hHm hDn hOk hBud hτ₂ hnn hMcl v₀ hlf h1 h2 (fun i Pr w' hw' x => h3 i Pr w' hw' x) (A₃ := o.A₃) (H := H) (gau := gau) (ex := ex) S1 S2 S3 hL hQn hNc b3' b4' b5
    hsep' hMt hκ hO bΦ bΘ bρ ho.res ho.bβ ho.nt ho.τ0 ho.ε0 ho.thr ho.sup ho.m16 ho.mo1 ho.moE ho.mA ho.aA ho.top ho.sq ho.Cp1 ho.dd ho.θ0 ho.θ1 hη ho.kt ho.bβ0 ho.e0 ho.t0 e0
    (lt_of_le_of_lt ho.len ho.a1) h72 hc0 hC0 hpe hpe1 hK hP ho.cfg ho.E0 ho.Mn1 ho.tp1 ho.En ho.Ee ho.mu
    (ℓ := (o.nl : ℝ≥0∞) * (ENNReal.ofReal (L.scale Q.1) / o.tp)) (Ab := o.Ab * ENNReal.ofReal (L.scale Q.1)) (Pw := o.Pw * ENNReal.ofReal (L.scale Q.1))
    (fun β => by
      have k1 : ((7 * Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) + 3 * (Fintype.card (TT lf (slb β)) * 2) : ℕ) : ℝ≥0∞) ≤ (o.nl : ℕ) :=
        Nat.cast_le.2 (ho.nl β)
      push_cast at k1
      exact mul_le_mul_left k1 _)
    (by
      have k1 : ((3 : ℕ) : ℝ≥0∞) ≤ (o.nl : ℕ) := Nat.cast_le.2 ho.nl3
      push_cast at k1
      exact mul_le_mul_left k1 _)
    (le_of_eq (len_cast o.nl (L.scale Q.1) ho.tp1)) (fun β => mul_le_mul_left (ho.ab β) _) (fun β => mul_le_mul_left (ho.pw β) _) (mul_le_mul_left ho.pw3 _)
  -- the invisible uses
  have hi := att_inv (gau := gau) (ex := ex) (α₀ := α₀) (i₀ := i₀) (at₁ := at₁) (ρ := ρ) hc0 hC0 hQ hGQ hSS hSQ h1 h2 (hw0 := H.w0) hKb S1 hL bΘ hsep' ho.i0 ho.m16 hpe
    (t := ENNReal.ofReal o.t) ⟨(ENNReal.ofReal_pos.2 ho.t0).ne', ENNReal.ofReal_ne_top⟩
  refine leafE_of (Gr := Gr) h1 (fun i Pr w' hw' x => h3 i Pr w' hw' x) (fun T hT => ?_) (pe := pe) (by linarith) hpe1 ?_ ha ho.a1 ?_
    (Pw := cost3 pe (ENNReal.ofReal o.t) (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal o.mo ^ (1 / 2 : ℝ))
      (ENNReal.ofReal (eIa (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K bd K)) (ENNReal.ofReal (eIa (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K bd K))
        (ENNReal.ofReal (eIa (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K bd K)) * ENNReal.ofReal (L.scale Q.1))
  · obtain ⟨St, k1, k2, k3⟩ := hv T hT
    refine ⟨St, k1, k2.trans (mul_le_mul_of_nonneg_right ho.len hw.le), le_trans k3 ?_⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_left ho.fin (ENNReal.ofReal (L.scale Q.1)))
    rw [ENNReal.ofReal_mul' hw.le, ENNReal.ofReal_mul' hw.le]
    unfold aTop
    ring
  · obtain ⟨𝒞, c1, c2⟩ := hi
    refine ⟨𝒞, c1.trans ?_, c2⟩
    have k3 : 3 / o.t ≤ a := by
      refine le_trans ?_ ho.len
      have k4 : 3 / o.t ≤ 20 / o.t := div_le_div_of_nonneg_right (by norm_num) ht0.le
      linarith
    have k5 : (3 : ℝ≥0∞) * (ENNReal.ofReal (L.scale Q.1) / ENNReal.ofReal o.t) = ENNReal.ofReal (3 / o.t * L.scale Q.1) := by
      have h30 : (0 : ℝ) ≤ 3 := by norm_num
      have e1 : 3 / o.t * L.scale Q.1 = 3 * (L.scale Q.1 / o.t) := by ring
      rw [e1, ENNReal.ofReal_mul h30, ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_ofNat]
    rw [k5]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right k3 hw.le)
  · rw [← mul_assoc]
    exact mul_le_mul_left ho.inv _

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# One attempt

* `vy_ex` — a vertex; `sepE_qp` — the size of the constant in the separation of the clusters of an attempt;
* `AttNum` — the numerical conditions for all leaves of an attempt, for all values of the quantities which `attempt_loc` and `att_data` produce;
* **`att_one`** — `attempt_loc`, `att_leafE` and `att_sum` together: the active form of an attempt outside stopped cells, under `AttNum`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (Vec Dat Lab Leaf Tg Budget srch srch_len srch_inv srch_init)
open Side (Sepd)
open TagGraph (TagT)
open TagPath (pathH)
open Near (L72)
open Sec6 (Ky Vy Vx ret dL dL_facts dM nV pM tg0 kB kL d_bound nV_qp poly_qp budget_of)
open Sec7 (Grow Gc cB bG wG msk Crt Lw att_grow att_sep bud_ex)
open Sec10 (SegSet wo wT dw rl rl_0 Hs Ys Ms actF DK attempt_loc sizes depth_le dw_add wo_length lsT_len)
open Quasi (qp qp_mono one_le_qp qp_pos)
open scoped Classical ENNReal NNReal

noncomputable section

/-- There is a vertex. -/
theorem vy_ex {H : ℕ} (hH : 2 ≤ H) : Nonempty (Vy H) := by
  refine ⟨⟨tg0, ⟨hH, ?_, fun i _ => i.elim0⟩⟩⟩
  show ((Fintype.card (Fin 0) : ℕ) : ℝ) ≤ Real.log (H : ℝ)
  rw [Fintype.card_fin, Nat.cast_zero]
  exact Real.log_natCast_nonneg _

/-- The constant in the separation of the clusters is quasipolynomial. -/
theorem sepE_qp (m d1 : ℕ) : ∃ C : ℕ, ∀ (K : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x →
    (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 ≤ qp C x := by
  obtain ⟨X, hX⟩ : ∃ X : {q : ℕ × ℝ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2} → ℝ, X = fun i => i.1.2 := ⟨_, rfl⟩
  have x0 : ∀ i, 0 ≤ X i := fun i => by
    rw [hX]
    exact (Nat.cast_nonneg _).trans i.2.2
  have hH : QP X fun i => ((Hs m i.1.1 : ℕ) : ℝ) := ⟨m + 10, fun i => by
    rw [hX]
    exact (sizes m i.2.1 i.2.2).2.1⟩
  have hd : QP X fun i => ((dL d1 (Hs m i.1.1) : ℕ) : ℝ) := by
    refine ⟨kL d1 (m + 10), fun i => ?_⟩
    have h1 : ((dL d1 (Hs m i.1.1) : ℕ) : ℝ) ≤ (((dL d1 (Hs m i.1.1)) ^ 30 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_self_pow (by norm_num) _)
    have h2 : ((Hs m i.1.1 : ℕ) : ℝ) ≤ qp (m + 10) (X i) := by
      rw [hX]
      exact (sizes m i.2.1 i.2.2).2.1
    exact (h1.trans (d_bound d1 (x0 i) h2)).trans (poly_qp _ _)
  have hV : QP X fun i => ((nV (Hs m i.1.1) : ℕ) : ℝ) := by
    refine ⟨m + 10 + 7, fun i => nV_qp (x0 i) ?_⟩
    rw [hX]
    exact (sizes m i.2.1 i.2.2).2.1
  have hE : QP X fun i => max (Real.exp (i.1.1 : ℝ)) 1 := by
    refine QP.max x0 ⟨m + 10, fun i => ?_⟩ (QP.const x0 1)
    rw [hX]
    exact (sizes m i.2.1 i.2.2).2.2.2.1
  have h1 := QP.npow x0 (QP.nadd x0 (QP.nadd x0 hd hV) (QP.nat x0 2)) (PO.nat x0 10)
  have h2 := QP.nadd x0 (QP.nmul x0 (QP.nat x0 4) hH) (QP.nat x0 1)
  obtain ⟨C, hC⟩ := QP.mul x0 (QP.nmul x0 h1 h2) (QP.sq x0 hE (fun i => zero_le_one.trans (le_max_right _ _)) 2) fun i => sq_nonneg _
  refine ⟨C, fun K x hK hx => ?_⟩
  have h := hC ⟨(K, x), hK, hx⟩
  rw [hX] at h
  exact h

/-- **The numerical conditions for all leaves of an attempt.** -/
def AttNum (C₁ C₂ Cres c0 C0 pe q : ℝ) (Cq : ℝ≥0∞) (m d1 Kh Kx K₁ c₀ C K N₁ P : ℕ) (η x : ℝ) (pI : Inp) (bd : LBud) (κ a ηm : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (ν τ₂ : ℝ), 1 ≤ ν → ν ≤ qp K₁ x → 0 ≤ τ₂ → τ₂ * (qp Kx x * ν) ≤ 1 →
    ∀ (u₀ : Fin 4) (lf : Leaf), lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) u₀ none (fun _ => []) →
    ∀ (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ), 0 ≤ δc → δc ≤ 1 / κ → |α₀| ≤ 1 → (Df : ℝ) ≤ qp C (x + P) → 0 ≤ WΦ → WΦ ≤ qp (c₀ + c₀) (x + P) →
      ∃ o : LPar, LeafNum C₁ C₂ Cres c0 C0 pe q Cq K m N₁ P ((dL d1 (Hs m K)) ^ 30) η x τ₂ (√(max (Real.exp K) 1 ^ 2 * ν)) (√(max (Real.exp K) 1 ^ 2 * qp Kh x))
        pI bd (4 * Hs m K + ⌊ν⌋₊) (nV (Hs m K) * Ms m K) κ α₀ Df δc WΦ lf o a ηm B

/-- **One attempt.**  The constants are chosen in the order of the quantifiers; the numerical conditions `AttNum` are the only hypothesis on the
parameters which is left. -/
theorem att_one {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ (C₁ C₂ Cres : ℝ) (d1 Kh Kx₀ : ℕ),
    0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ Kx : ℕ, Kx₀ ≤ Kx → ∃ K₁ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∃ C : ℕ, c ≤ C ∧
    ∀ (K P : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x → 2 ≤ P → (P : ℝ) ≤ Real.exp x →
    -- the parameters of the modes and of the budgets
    ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ qp c (x + P) → ∀ {Mm : ℝ} {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ}, 1 ≤ Mm → 4 * (Hs m K : ℝ) + qp K₁ x ≤ Mm →
    dM (Hs m K) + dM (Hs m K) ≤ dq → 0 ≤ cr → 0 < e₀ → 0 < κ₀ → 1 ≤ (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀).K →
    ∀ {bd : LBud}, 2 ≤ bd.D → cB 5 (Hs m K) + 1 ≤ bd.D → 4 * (Hs m K : ℝ) + qp K₁ x ≤ bd.D → max (Real.exp K) 1 ≤ bd.D →
    Nat.clog 2 ((dL d1 (Hs m K)) ^ 30) + 1 ≤ bd.m → bd.Θ = 2 → bd.Φ = 1 → bd.ρ = 2 →
    4 * (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + ⌊qp K₁ x⌋₊) : ℕ) : ℝ) ≤ bd.NG →
    ∀ {qe η pe q : ℝ} {Cq : ℝ≥0∞} {N₁ : ℕ}, L72 q c0 C0 4 Cq → 2 / 3 ≤ pe → pe ≤ 1 → ∀ {a ηm : ℝ} {B : ℝ≥0∞}, 0 ≤ a → 0 < ηm →
    AttNum C₁ C₂ Cres c0 C0 pe q Cq m d1 Kh Kx K₁ c₀ C K N₁ P η x (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀) bd κ a ηm B →
    ∀ {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ}
      {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)},
      SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m) η L V S₀ w σ f Y G M M' L₂ L₃ →
      cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) → ∀ p : Fin 3,
      ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
        ∑ J ∈ St, L.scale J.1 ≤ (ε + ((dL d1 (Hs m K)) ^ 30 * 2 : ℕ) * a) * L.scale Q.1 ∧
        ∑ I ∈ offS L S St, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal ηm) ‖actF L V w σ f G M M' L₂ L₃ K p I‖ₑ ≤
          (((dL d1 (Hs m K)) ^ 30 * 2 : ℕ) * B + ENNReal.ofReal (Real.exp (-x)) + (4 * (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀).K : ℕ) * ENNReal.ofReal ηm) *
            ENNReal.ofReal (L.scale Q.1) := by
  obtain ⟨d1, Kn, hatt⟩ := attempt_loc hc0 hC0 m hε hε1
  obtain ⟨C₁, C₂, Cres, Kh, hC₁, hC₂, hCr, hleaf⟩ := att_leafE (DK C0) (kB d1 (m + 10)) Kn
  obtain ⟨Kx₀, hKx₀⟩ := sepE_qp m d1
  refine ⟨C₁, C₂, Cres, d1, Kh, Kx₀, hC₁, hC₂, hCr, fun Kx hKx => ?_⟩
  obtain ⟨K₁, hatt⟩ := hatt Kx
  obtain ⟨c₀, hbud⟩ := bud_ex m d1 K₁
  refine ⟨K₁, c₀, fun c hc => ?_⟩
  obtain ⟨C, hC, hleaf⟩ := hleaf c₀ c hc
  refine ⟨C, hC, ?_⟩
  intro K P x hK hx hP hPx κ hκ hκ' Mm dq I₀ cr e₀ U₀ κ₀ hMm hDMm hdq r0 r1 r2 hKb bd b2 b3 b4 b5 b6 bΘ bΦ bρ bN qe η pe q Cq N₁ h72 hpe hpe1 a ηm B ha hη hnum
    L V Q S₀ S w σ f Y G M M' L₂ L₃ hs hQ hGQ hSS hSQ p
  have hx0 : 0 ≤ x := (Nat.cast_nonneg K).trans hx
  have hP0 : 0 < P := by omega
  have hy : 0 ≤ x + (P : ℝ) := add_nonneg hx0 (Nat.cast_nonneg P)
  have hw : 0 < L.scale Q.1 := L.scale_pos Q.1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes m hK hx
  have s1' : 2 ≤ Hs m K := s1
  -- the attempt
  have hd36 := (dL_facts d1 (Hs m K)).2.1
  have hd : 10 ≤ dL d1 (Hs m K) := by omega
  obtain ⟨Hed, u1, u2, hatt⟩ := hatt K P x hK hx hP0 hPx
  have u1' : 1 ≤ Hed := by omega
  obtain ⟨Kd, hKd⟩ : ∃ Kd, Kd = max 1 (Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K)))) := ⟨_, rfl⟩
  have hKd1 : 1 ≤ Kd := by
    rw [hKd]
    exact le_max_left _ _
  have hKd2 : Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K))) ≤ Kd := by
    rw [hKd]
    exact le_max_right _ _
  obtain ⟨b, X₁, X₂, 𝒟, St₀, t1, t2, hret, hfail, hOk, nn, cat, v1, v2, hcat, _, hlen, hres, ⟨τ₂, w1, w2, w3, hMcl⟩, herr⟩ :=
    hatt hd Kd hKd1 hs hQ hSS hSQ p
  obtain ⟨Ht, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hbud K P x hK hx Hed u1 u2
  have hν0 : 0 ≤ nn ((dL d1 (Hs m K)) ^ 30 + 4) := zero_le_one.trans v2
  have Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m K)) := att_grow hs s1' hd p X₁ X₂ 𝒟 hcat
  obtain ⟨v₀⟩ := vy_ex (H := 3 * Hs m K) (by omega)
  have hOk0 := hOk 0 (rl_0 p)
  -- the budget
  have hY1 : 1 ≤ Ys m K := by
    have h1 : (0 : ℝ) ≤ (Hs m K : ℝ) * (Real.exp K + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.exp_pos (K : ℝ)])
    unfold Ys
    linarith
  have hM1 : 1 ≤ Ms m K := Nat.ceil_pos.2 (Real.exp_pos _)
  have hBud : Budget (kB d1 (m + 10)) x ((dL d1 (Hs m K)) ^ 30) P (3 * Hs m K) (Ms m K) (nV (Hs m K)) (max (Real.exp K) 1 ^ 2) (nV (Hs m K)) (Ys m K ^ 4) :=
    budget_of d1 hx0 hM1 hY1 s2 s2 (hPx.trans s5) s3 s4 s6
  have hDn : 0 < max (Real.exp (K : ℝ)) 1 ^ 2 := pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) 2
  -- the depths
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℕ, b₁ = S.sup fun I => dw Q I := ⟨_, rfl⟩
  have hdb : ∀ I ∈ S, dw Q I ≤ b₁ := fun I hI => by
    rw [hb₁]
    exact le_sup (f := fun I => dw Q I) hI
  obtain ⟨Kb, hKbe⟩ : ∃ Kb, Kb = (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀).K := ⟨_, rfl⟩
  have hKb' : 1 ≤ Kb := by
    rw [hKbe]
    exact hKb
  obtain ⟨Sd, hSd⟩ : ∃ Sd, Sd = (range (b₁ + 1)).filter fun s => 4 * Kb ≤ s := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (b₁ + 4) * Kb := ⟨_, rfl⟩
  have hbN : b₁ + 4 ≤ N := by
    rw [hN]
    exact Nat.le_mul_of_pos_right _ hKb'
  have S1 : ∀ s ∈ Sd, 4 * Kb ≤ s := fun s hs' => by
    rw [hSd] at hs'
    exact (mem_filter.1 hs').2
  have S0 : ∀ s ∈ Sd, s ≤ b₁ := fun s hs' => by
    rw [hSd] at hs'
    have := mem_range.1 (mem_filter.1 hs').1
    omega
  have S2 : ∀ s ∈ Sd, s < (b₁ + 4) * Kb := fun s hs' => by
    have := S0 s hs'
    rw [← hN]
    omega
  have S3 : ∀ s ∈ Sd, s ≤ N := fun s hs' => by
    have := S0 s hs'
    omega
  have S4 : b₁ * Kb ≤ N := by
    rw [hN]
    exact Nat.mul_le_mul_right _ (by omega)
  -- the separation
  have hA : ∀ u ∈ ret (wT L S Q) 𝒟, u.length ≤ N ∧ ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u := by
    intro u hu
    refine ⟨?_, (hfail u hu).2⟩
    obtain ⟨I, hI, e⟩ := hu.1
    have h1 := hdb I hI
    rw [← e, wo_length]
    omega
  have hEν : τ₂ * ((((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 * nn ((dL d1 (Hs m K)) ^ 30 + 4)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hν0) w1) w2
    exact (hKx₀ K x hK hx).trans (qp_mono hKx hx0)
  have hR : ∀ u, ∀ c ∈ cat u, Separate.IsRes c.res := fun u c hc' => (hres u c hc').1
  have hsep := fun (c : ℕ) (i : Fin 4) => att_sep hs hd p X₁ X₂ 𝒟 Gr hA hR v2 hlen w1 w3 le_rfl hEν c i
  -- the numbers of columns
  have hQn : ∀ i u, ((atB hs Q).ls i u).length ≤ Hs m K := fun i u =>
    (lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans (hs.data.len (σ.symm i) (u ++ wo L V Q))
  have hNc : ∀ u, (cat u).length ≤ ⌊nn ((dL d1 (Hs m K)) ^ 30 + 4)⌋₊ := fun u => Nat.le_floor (hlen u)
  have hD' : ((4 * Hs m K + ⌊nn ((dL d1 (Hs m K)) ^ 30 + 4)⌋₊ : ℕ) : ℝ) ≤ 4 * (Hs m K : ℝ) + qp K₁ x := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h1 := (Nat.floor_le hν0).trans v1
    linarith
  have hD := hD'.trans b4
  have hNG : 4 * (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + ⌊nn ((dL d1 (Hs m K)) ^ 30 + 4)⌋₊) : ℕ) : ℝ) ≤ bd.NG := by
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.floor_le_floor v1) _))) (by norm_num)) bN
  -- the leaves
  have hL1 : 1 ≤ (dL d1 (Hs m K)) ^ 30 := Nat.one_le_pow _ _ (by omega)
  have hlf : ∀ lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) (σ 0) none (fun _ => []),
      leafE Gr N Kb Sd (ENNReal.ofReal ηm) a (B * ENNReal.ofReal (L.scale Q.1)) lf := by
    intro lf hlf
    have hwd : ∀ i, (lf.wd i).length + 1 ≤ bd.m := fun i => by
      have h1 := (srch_inv _ 1 _ (σ 0) none _ (srch_init hL1 (Nat.le_pow_clog one_lt_two _) (σ 0)) lf hlf).len i
      omega
    have hMt : ∀ x' ∈ Ro (cellLeft L Q) (L.scale Q.1), ∑ g, (Sd.filter fun s =>
        acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m K) lf Kb Sd true g s (gi (cellLeft L Q) (L.scale Q.1) s x')).card ≤ nV (Hs m K) * Ms m K := fun x' _ =>
      mt_bd (D := atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) hw (fun _ _ _ h => h.2.1) hOk0.act hOk0.grc Sd x'
    rw [hKbe] at S1 S2 S4 hMt ⊢
    exact hleaf hs hd p X₁ X₂ 𝒟 Gr hc0 hC0 hK hP hQ hGQ hSS hSQ (fun u hu => (hfail u hu).2) le_rfl hDn hOk hBud w1 v2 hMcl v₀ hR hlen u1 u1' hKd2 hy g1 g2 g3 g4 g5 g6
      g7 (g8 _ hν0 v1) hlf hκ hκ' hMm (hD'.trans hDMm) hdq r0 r1 r2 hKb hQn hNc b2 b3 hD b5 hwd bΘ bΦ bρ (hsep lf.col) hNG S1 S2 S3 S4 hMt h72 hpe hpe1 hη
      (hnum _ τ₂ v2 v1 w1 w2 (σ 0) lf hlf)
  -- the sum
  obtain ⟨St, k1, k2, k3⟩ := att_sum hc0 hC0 hQ hSS hSQ Gr (fun u hu => (hfail u hu).2) t1 t2 hret herr (N := N) (Kb := Kb) (Sd := Sd) (fun I hI h4 => by
    rw [hSd]
    exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hdb I hI)), h4⟩) S3 hlf
  have hcnt : (srch (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) (σ 0) none (fun _ => [])).length ≤ (dL d1 (Hs m K)) ^ 30 := by
    have h := srch_len (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) (σ 0) none (fun _ => []) hL1
    omega
  have hcnt2 := Nat.mul_le_mul_right 2 hcnt
  refine ⟨St, k1, k2.trans (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcnt2) ha) _) hw.le), k3.trans ?_⟩
  rw [← hKbe, add_mul, add_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc _ B _]
  exact add_le_add_left (add_le_add_left (mul_le_mul_left (Nat.cast_le.2 hcnt2) _) _) _

end

end TrilinearHilbert.Manuscript.Core

/-!
# The small overhead of Section 10.3

The scale `ℓ` is the logarithm of the accuracy: `QP ℓ f` says that `f` is a small overhead, `f ≤ exp(C (1 + ℓ)^C)`.

* `cw_ov`, `vw_ov`, `cGo_ov`, `cTo_ov` — the constants of the product projections depend on the budget `D` of the main columns through its logarithm only;
* `cC_ov` — the length of the chains of linked events depends on the logarithm of the number of primaries at a cell and on the dimension only;
* `eOf_le`, `eSd_le` — the errors of the offsets and of almost orthogonality are at most `1`;
* **`eEa_ov`** — the energy of the fixed side stacks is a small overhead: neither the block length nor the number `P` of pads enters;
* `eBa_le`, `eIa_le` — the full square budgets of the sides are at most the block length times a small overhead;
* **`nb19_le`** — the near-band estimate in the form of (37).
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes
open Side (cwD vwD cwD_nonneg vwD_nonneg)
open Quasi (qp qp_mono one_le_qp qp_pos)
open Near (nb19 Knb Ucap lgc)
open Side (jw)
open scoped Classical ENNReal NNReal

noncomputable section

section Fam

variable {ι : Type*} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) {D : ι → ℝ} (hD : ∀ i, 2 ≤ D i) (hL : QP ℓ fun i => Real.log (2 * D i)) {m : ι → ℕ}
  (hm : PO ℓ fun i => (m i : ℝ))

include hℓ hD hL hm in
theorem base_ov : QP ℓ fun i => stageBase (D i) (m i) := by
  have h0 : ∀ i, 0 ≤ Real.log (2 * D i) := fun i => Real.log_nonneg (by linarith [hD i])
  have h1 : QP ℓ fun i => ((m i : ℝ) + 1) ^ 3 := QP.sq hℓ (QP.add hℓ hm.qp (QP.const hℓ 1)) (fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one) 3
  exact QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2048) h1 fun i => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 3) hL h0

include hℓ hD hL hm in
theorem cw_ov : QP ℓ fun i => cwD (D i) (m i) := by
  have h2 : PO ℓ fun i => ((2 * (m i + 1) : ℕ) : ℝ) := by
    refine PO.mono (PO.mul hℓ (PO.const hℓ 2) (PO.add hℓ hm (PO.const hℓ 1)) fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one) fun i => le_of_eq ?_
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact QP.pow hℓ (base_ov hℓ hD hL hm) (fun i => by linarith [(base_bounds (D i) (hD i) (m i) (m i) le_rfl).1]) h2

/-- The constants grow with the length of the word. -/
theorem cwD_mono {D : ℝ} (hD : 2 ≤ D) {j m : ℕ} (h : j ≤ m) : cwD D j ≤ cwD D m := by
  have h1 := (base_bounds D hD j j le_rfl).1
  have h0 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
  have h2 : stageBase D j ≤ stageBase D m := by
    have h3 : ((j : ℝ) + 1) ^ 3 ≤ ((m : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_le_add (Nat.cast_le.2 h) le_rfl) 3
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) h0
  unfold cwD
  exact (pow_le_pow_left₀ (by linarith) h2 _).trans (pow_le_pow_right₀ (by linarith) (by omega))

include hℓ hD hL hm in
theorem vw_ov : QP ℓ fun i => vwD (D i) (m i + 1) := by
  have h1 : QP ℓ fun i => ((m i : ℝ) + 1) * cwD (D i) (m i) :=
    QP.mul hℓ (QP.add hℓ hm.qp (QP.const hℓ 1)) (cw_ov hℓ hD hL hm) fun i => cwD_nonneg (hD i) _
  refine QP.mono h1 fun i => ?_
  have h2 : vwD (D i) (m i + 1) ≤ ∑ _j ∈ range (m i + 1), cwD (D i) (m i) :=
    sum_le_sum fun j hj => cwD_mono (hD i) (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine h2.trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

include hℓ hD hL hm in
theorem cGo_ov {c : ι → ℕ} (hc : QP ℓ fun i => (c i : ℝ)) : QP ℓ fun i => cGo (c i) 2 (D i) (m i) := by
  have h1 : QP ℓ fun i => cwD (D i) 1 := cw_ov hℓ hD hL (m := fun _ => 1) (PO.nat hℓ 1)
  have h2 : QP ℓ fun i => 10 * ((c i : ℝ) + 1) := QP.mul hℓ (QP.const hℓ 10) (QP.add hℓ hc (QP.const hℓ 1)) fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one
  have h3 := QP.sq hℓ h1 (fun i => cwD_nonneg (hD i) _) 2
  have h4 := QP.sq hℓ (vw_ov hℓ hD hL hm) (fun i => vwD_nonneg (hD i) _) 2
  have h5 := QP.mul hℓ (QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2) h2 fun i => mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
    (QP.const hℓ ((2 : ℝ) ^ 2)) fun _ => by norm_num) h3 fun i => sq_nonneg _
  exact QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2) h5 fun i => mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (by norm_num)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one))) (by norm_num)) (sq_nonneg _)) h4 fun i => sq_nonneg _

include hℓ hD hL hm in
theorem cTo_ov : QP ℓ fun i => cTo 2 (D i) (m i) := by
  have h1 : QP ℓ fun i => cwD (D i) 1 := cw_ov hℓ hD hL (m := fun _ => 1) (PO.nat hℓ 1)
  have h3 := QP.sq hℓ h1 (fun i => cwD_nonneg (hD i) _) 2
  have h4 := QP.sq hℓ (vw_ov hℓ hD hL hm) (fun i => vwD_nonneg (hD i) _) 2
  have h5 := QP.mul hℓ (QP.const hℓ (2 * (2 : ℝ) ^ 2)) h3 fun i => sq_nonneg _
  exact QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2) h5 fun i => mul_nonneg (by norm_num) (sq_nonneg _)) h4 fun i => sq_nonneg _

include hℓ in
/-- **The length of the chains of linked events** is a small overhead. -/
theorem cC_ov {p : ι → Inp} (hM1 : ∀ i, 1 ≤ (p i).M) (hM : QP ℓ fun i => Real.log (p i).M) (hd : QP ℓ fun i => ((p i).dm : ℝ)) :
    QP ℓ fun i => ((p i).cC : ℝ) := by
  have M0 : ∀ i, 0 ≤ Real.log (p i).M := fun i => Real.log_nonneg (hM1 i)
  have h1 : QP ℓ fun i => ((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) := by
    refine QP.mono (QP.mul hℓ (QP.const hℓ (1 / Real.log (11 / 10))) hM M0) fun i => (Int.floor_le _).trans (le_of_eq ?_)
    unfold Real.logb
    rw [one_div_mul_eq_div]
  have h2 : QP ℓ fun i => harm ⌊(p i).M⌋₊ :=
    QP.mono (QP.add hℓ (QP.const hℓ 1) hM) fun i => harmonic_le_one_add_log (p i).M (hM1 i)
  have h3 : QP ℓ fun i => (1 / 10 : ℝ)⁻¹ * (4 * ((p i).dm : ℝ)) :=
    QP.mul hℓ (QP.const hℓ _) (QP.mul hℓ (QP.const hℓ 4) hd fun _ => Nat.cast_nonneg _) fun _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h4 := QP.add hℓ h1 (QP.mul hℓ h3 h2 fun _ => harm_nonneg _)
  have L0 : ∀ i, (0 : ℝ) ≤ ((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) := fun i =>
    Int.cast_nonneg (Int.floor_nonneg.2 (Real.logb_nonneg (by norm_num) (hM1 i)))
  exact QP.ceil hℓ (QP.mul hℓ (QP.const hℓ (2 / (1 / 8192 : ℝ))) h4 fun i => add_nonneg (L0 i)
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (harm_nonneg _)))

include hℓ hm in
/-- The constant of the product jumps. -/
theorem jw_ov {K : ι → ℕ} (hK : QP ℓ fun i => ((Nat.clog 2 (K i + 1) : ℕ) : ℝ)) : QP ℓ fun i => jw (K i) (m i + 1) := by
  have hv : ∀ i, dyadicLength (K i) = ((Nat.clog 2 (K i + 1) : ℕ) : ℝ) + 1 := fun _ => rfl
  have hb : QP ℓ fun i => 1 + dyadicLength (K i) := QP.add hℓ (QP.const hℓ 1) (QP.add hℓ hK (QP.const hℓ 1))
  have b1 : ∀ i, 1 ≤ 1 + dyadicLength (K i) := fun i => by
    rw [hv]
    have h : (0 : ℝ) ≤ ((Nat.clog 2 (K i + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 := QP.mul hℓ (QP.add hℓ hm.qp (QP.const hℓ 1)) (QP.pow hℓ hb (fun i => zero_le_one.trans (b1 i)) hm) fun i =>
    pow_nonneg (zero_le_one.trans (b1 i)) _
  refine QP.mono h1 fun i => ?_
  have h2 : jw (K i) (m i + 1) ≤ ∑ _j ∈ range (m i + 1), (1 + dyadicLength (K i)) ^ m i :=
    sum_le_sum fun j hj => pow_le_pow_right₀ (b1 i) (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine h2.trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end Fam

/-! ### The small errors -/

/-- **The error of the offsets** is at most one, if the accuracy `κ` of the gauges beats the mean square of the frozen outputs. -/
theorem eOf_le {Dm Mt : ℕ} {WΦ δc κ : ℝ} {b : LBud} (hκ : 1 ≤ κ) (h0 : 0 ≤ δc) (hδ : δc ≤ 1 / κ) (hW : 0 ≤ WΦ) (hA : 0 ≤ MSrc.azB Dm WΦ b)
    (h : 2 * ((1 + WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt)) ≤ κ) : MSrc.eOf Dm WΦ δc κ b Mt ≤ 1 := by
  have k0 : 0 < κ := by linarith
  have hWD : 0 ≤ WΦ * Dm := mul_nonneg hW (Nat.cast_nonneg _)
  have hAM : 0 ≤ MSrc.azB Dm WΦ b * Mt := mul_nonneg hA (Nat.cast_nonneg _)
  have k1 : 1 / κ ≤ 1 := (div_le_one k0).2 hκ
  have k2 : δc ^ 2 ≤ 1 / κ := by
    rw [sq]
    calc δc * δc ≤ 1 / κ * 1 := mul_le_mul hδ (hδ.trans k1) h0 (one_div_pos.2 k0).le
      _ = 1 / κ := mul_one _
  have k3 : 1 / κ + δc ^ 2 * WΦ * Dm ≤ 1 / κ * (1 + WΦ * Dm) := by
    rw [mul_assoc, mul_add, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right k2 hWD)
  unfold MSrc.eOf
  calc 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt)) ≤ 2 * (1 / κ * (1 + WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k3 hAM) zero_le_two
    _ = 1 / κ * (2 * ((1 + WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt))) := by ring
    _ ≤ 1 / κ * κ := mul_le_mul_of_nonneg_left h (one_div_pos.2 k0).le
    _ = 1 := one_div_mul_cancel k0.ne'

/-- The small overhead in the energy of the linear sides. -/
def gSd (p : Inp) (b : LBud) : ℝ := 4 * (b.Θ ^ 2 * (cGo p.cC b.ρ b.D b.m * b.Φ)) + 1

theorem eSd_le {p : Inp} {b : LBud} (h : 4 * (p.κ ^ 2 * (p.D * p.W) * b.Bβ ^ 2 * ((b.NG * (10 * (p.cC + 1) * p.D) : ℕ) : ℝ)) ≤ 1) : eSd p b ≤ gSd p b :=
  add_le_add le_rfl h

/-- The small overhead in the freeze differences. -/
def gFz (b : LBud) : ℝ := 5 * (b.Θ ^ 2 * (2 * vwD b.D (b.m + 1) ^ 2 * b.Φ))

/-- The energies of the fixed side stacks, without the small errors. -/
def gEa (p : Inp) (b : LBud) (K : ℕ) : ℝ := 2 * (1 + gSd p b) + gFz b + 2 * b.Θ ^ 2 * K

theorem gSd_nonneg (p : Inp) {b : LBud} (hΦ : 0 ≤ b.Φ) : 1 ≤ gSd p b :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (cGo_nonneg _ _ _ _) hΦ)))

theorem gFz_nonneg {b : LBud} (hΦ : 0 ≤ b.Φ) : 0 ≤ gFz b :=
  mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hΦ))

theorem gEa_one (p : Inp) {b : LBud} (hΦ : 0 ≤ b.Φ) (K : ℕ) : 4 ≤ gEa p b K := by
  have h1 := gSd_nonneg p hΦ
  have h2 := gFz_nonneg hΦ
  have h3 : 0 ≤ 2 * b.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  unfold gEa
  linarith

theorem eEa_le {p : Inp} {b : LBud} {Dm Mt K : ℕ} {WΦ δc κ : ℝ} (h1 : MSrc.eOf Dm WΦ δc κ b Mt ≤ 1) (h2 : eSd p b ≤ gSd p b) :
    eEa p b Dm WΦ δc κ Mt K ≤ gEa p b K := by
  unfold eEa gEa gFz
  linarith

/-- **The full square budgets** are the block length times the small overhead. -/
theorem eBa_le {p : Inp} {b : LBud} {Dm Mt K : ℕ} {WΦ δc κ : ℝ} (hΦ : 0 ≤ b.Φ) (h1 : MSrc.eOf Dm WΦ δc κ b Mt ≤ 1) (h2 : eSd p b ≤ gSd p b) :
    eBa p b Dm WΦ δc κ Mt K ≤ 9 * ((p.K : ℝ) + 1) * gEa p b K := by
  have k0 : (0 : ℝ) ≤ p.K := Nat.cast_nonneg _
  have g1 := gSd_nonneg p hΦ
  have g2 := gFz_nonneg hΦ
  have g3 : 0 ≤ 2 * b.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have e1 : eFz p b = p.K * gFz b := by
    unfold eFz gFz
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have e2 : MSrc.eSide p b Dm WΦ δc κ Mt = 3 * (eFz p b + MSrc.eOf Dm WΦ δc κ b Mt + p.K * eSd p b) := rfl
  have k1 : (p.K : ℝ) * eSd p b ≤ p.K * gSd p b := mul_le_mul_of_nonneg_left h2 k0
  have k2 : (p.K : ℝ) * MSrc.eOf Dm WΦ δc κ b Mt ≤ p.K * 1 := mul_le_mul_of_nonneg_left h1 k0
  have k3 : 0 ≤ (p.K : ℝ) * gFz b := mul_nonneg k0 g2
  have k4 : (p.K : ℝ) * 1 ≤ p.K * gSd p b := mul_le_mul_of_nonneg_left g1 k0
  have k5 : 0 ≤ (p.K : ℝ) * (2 * b.Θ ^ 2 * K) := mul_nonneg k0 g3
  have e3 : eBa p b Dm WΦ δc κ Mt K = 3 * (p.K * gFz b + MSrc.eOf Dm WΦ δc κ b Mt + p.K * eSd p b) +
      2 * (p.K * gFz b) + 4 * (p.K * MSrc.eOf Dm WΦ δc κ b Mt) + 4 * (p.K * eSd p b) + 2 * b.Θ ^ 2 * K := by
    unfold eBa
    rw [e2, e1]
    ring
  have e4 : 9 * ((p.K : ℝ) + 1) * gEa p b K = 18 * p.K + 18 * (p.K * gSd p b) + 9 * (p.K * gFz b) + 9 * (p.K * (2 * b.Θ ^ 2 * K)) +
      18 + 18 * gSd p b + 9 * gFz b + 9 * (2 * b.Θ ^ 2 * K) := by
    unfold gEa
    ring
  rw [e3, e4]
  linarith

theorem eIa_le {p : Inp} {b : LBud} {K : ℕ} (hΦ : 0 ≤ b.Φ) : eIa p.K b K ≤ ((p.K : ℝ) + 1) * gEa p b K := by
  have k0 : (0 : ℝ) ≤ p.K := Nat.cast_nonneg _
  have g1 := gSd_nonneg p hΦ
  have g2 := gFz_nonneg hΦ
  have g3 : 0 ≤ 2 * b.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have e1 : eIa p.K b K = p.K * gFz b + 2 * b.Θ ^ 2 * K := by
    unfold eIa gFz
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have e2 : ((p.K : ℝ) + 1) * gEa p b K = p.K * gFz b + 2 * b.Θ ^ 2 * K + (p.K * (2 * (1 + gSd p b)) + p.K * (2 * b.Θ ^ 2 * K) + 2 * (1 + gSd p b) + gFz b) := by
    unfold gEa
    ring
  rw [e1, e2]
  exact le_add_of_nonneg_right (add_nonneg (add_nonneg (add_nonneg (mul_nonneg k0 (by linarith)) (mul_nonneg k0 g3)) (by linarith)) g2)

/-- **The energy of the fixed side stacks is a small overhead.** -/
theorem gEa_ov {ι : Type*} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) {p : ι → Inp} {b : ι → LBud} (hD : ∀ i, 2 ≤ (b i).D)
    (hL : QP ℓ fun i => Real.log (2 * (b i).D)) (hm : PO ℓ fun i => ((b i).m : ℝ)) (hΘ : ∀ i, (b i).Θ = 2) (hΦ : ∀ i, (b i).Φ = 1) (hρ : ∀ i, (b i).ρ = 2)
    (hM1 : ∀ i, 1 ≤ (p i).M) (hM : QP ℓ fun i => Real.log (p i).M) (hd : QP ℓ fun i => ((p i).dm : ℝ)) {K : ι → ℕ} (hK : QP ℓ fun i => (K i : ℝ)) :
    QP ℓ fun i => gEa (p i) (b i) (K i) := by
  have h1 := cGo_ov hℓ hD hL hm (cC_ov hℓ hM1 hM hd)
  have h2 := QP.sq hℓ (vw_ov hℓ hD hL hm) (fun i => vwD_nonneg (hD i) _) 2
  have h3 := QP.add hℓ (QP.add hℓ (QP.add hℓ (QP.const hℓ 4) (QP.mul hℓ (QP.const hℓ 32) h1 fun _ => cGo_nonneg _ _ _ _))
    (QP.mul hℓ (QP.const hℓ 40) h2 fun _ => sq_nonneg _)) (QP.mul hℓ (QP.const hℓ 8) hK fun _ => Nat.cast_nonneg _)
  refine QP.mono h3 fun i => le_of_eq ?_
  unfold gEa gSd gFz
  rw [hΘ i, hΦ i, hρ i]
  ring

/-! ### The near-band estimate -/

/-- **The near-band estimate at power one**, in the form of (37): the block length enters through its logarithm and through the power `11 (q - 2)`. -/
theorem nb19_le {q c0 C0 : ℝ} {K N : ℕ} {Cq : ℝ≥0∞} {P E Mn t : ℝ≥0} {G : ℝ} (h1 : 1 + Real.log ((K : ℝ) + 2) ≤ G) (h2 : ((Ucap t Mn E : ℝ≥0) : ℝ) ≤ G) :
    nb19 q c0 C0 K N Cq (ENNReal.ofReal 4) P E Mn t ≤
      4096 * Cq * ((1 + localFormConstant c0 C0 q N) * ((P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (ENNReal.ofReal (G ^ 2) * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2)))))) := by
  have g0 : 0 ≤ G := (NNReal.coe_nonneg _).trans h2
  have k1 : ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) ≤ ENNReal.ofReal G := ENNReal.ofReal_le_ofReal h1
  have k2 : ((Ucap t Mn E : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal G := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h2
  have k3 : ENNReal.ofReal (G ^ 2) = ENNReal.ofReal G * ENNReal.ofReal G := by
    rw [sq, ENNReal.ofReal_mul g0]
  have k4 : (64 : ℝ≥0∞) * (4 * ENNReal.ofReal 4) = 1024 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  unfold nb19 Knb
  rw [k3, k4]
  calc 4 * ((1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * 1024) *
        ((Ucap t Mn E : ℝ≥0) : ℝ≥0∞) * (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) ≤
      4 * ((1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal G * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * 1024) * ENNReal.ofReal G *
        (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right k1 _) _) _) _) k2) _
    _ = 4 * 1024 * Cq * ((1 + localFormConstant c0 C0 q N) * ((P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (ENNReal.ofReal G * ENNReal.ofReal G *
          ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2)))))) := by ring
    _ = _ := by norm_num

end

end TrilinearHilbert.Manuscript.Core

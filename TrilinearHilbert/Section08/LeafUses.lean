/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.LeafEstimate
import TrilinearHilbert.Section08.ModeOutputs

/-!
# Section 8: visible and invisible uses of a leaf

## Contents

1. The whole outputs of an attempt
2. The square budgets of the sides at their uses
3. Counts and choices for a leaf of an attempt
4. The visible uses of one leaf of an attempt
5. The invisible uses of one leaf of an attempt
6. The mode construction for one leaf of an attempt
-/

/-!
# The whole outputs of an attempt

* `lcR` — the localized outputs of a slot without the two root projections of a basic argument; **`lr_out`** — their vectors at a use;
* `atR`, `roU` — the localization and the inputs of a rolling slot; `roU_ph`;
* `roU_sum`, `roU_cell` — the budget and the size of the inputs of a rolling slot;
* `atR_sepd`, `atR_th`, `atR_mk`, `atR_bm`, `atR_use` — the conditions of `msrc_leaf` for the localization of a rolling slot;
* `vA` — the whole outputs of the four slots;
* **`part_eq`** — the contribution of a leaf at a cell of the attempt, as a sum over the refined groups active there;
* `vis`, **`part_split`** — the visible and the invisible uses, and the contribution of the leaf as two sums over groups.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg jj)
open Side (Sepd Cu)
open TagGraph (TagT)
open VonNeumann (nrm)
open LocalFit (ca cr cr_pos)
open Decomposition (ν0)
open Near (Ok2 cel cel_iff dpt dpt_cel ph ph_ok gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt glu Grow Gz Gc Czg CrtZ AcZ cB bG wG msk Crt gat gat_inh cz_step gz_sepd pad pad_lt jj_le bmG mkG twd uu lcG rtA leaf_ref acz_uniq mtG attz_glob)
open Sec10 (SegSet wo wT dw wo_app wW wW_eq ca_below rl arg Hs ca_wo cr_wo index_range adm_cell)
open Modes (Zfr pads lpt gi_lpt)
open scoped Classical ENNReal

noncomputable section

/-! ### The localization of a rolling slot -/

section Rolling

variable {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- A numbering of the choices of pads. -/
def eA (𝒜 : Type*) [Fintype 𝒜] : Fin (Fintype.card 𝒜) ≃ 𝒜 := (Fintype.equivFin 𝒜).symm

/-- **The localized outputs of a slot without root projections**; the input is the one of the depth. -/
def lcR (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) (N b' c : ℕ) (lf : Leaf) (i : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) : LocIn a r (Gz T H N b' c) :=
  Sec7.locG Gr N b' c i (jj lf i) (nA := Fintype.card 𝒜) (fun q => θ (eA 𝒜 q)) (fun q => pk (eA 𝒜 q))
    (fun q => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk (eA 𝒜 q))) (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) 0

/-- **The vectors of the outputs at a use.** -/
theorem lr_out (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N h b' c : ℕ} (hN : h ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (lf : Leaf) (i : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) (pk : 𝒜 → List ℕ)
    (U : ℕ → LV (Sec7.gd (BCol.dat B T x y a r W z Act P) cat N) a r) {G : Gz T H N b' c} (hC : Czg G (wd h m)) :
    Sec7.UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m ((lcR Gr N b' c lf i θ pk).rlO U G h) =
      Sec7.UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Zfr (Sec7.hG Gr N) θ
        (fun a' => bmG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a'))
        (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (U h) G.1.1 h) := by
  have s1 := Sec7.zfr_equiv (Sec7.hG Gr N) (eA 𝒜) θ
    (fun a' (G : Gz T H N b' c) => gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 (jj lf i)) (pad (pk a') 0)))
    (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (U h) G h
  have s2 := Sec7.ug_zgat Gr hN hm (fun G : Gz T H N b' c => Czg G) hC i (fun G => .ball G.1.1 (jj lf i)) (fun a' : 𝒜 => pad (pk a') 0) θ
    (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (U h)
  exact (congrArg (Sec7.UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m) s1).trans s2

variable (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' c : ℕ} {lf : Leaf} {i : Fin 4} {𝒜 : Type*} [Fintype 𝒜] {θ : 𝒜 → ℂ}
  {pk : 𝒜 → List ℕ}

theorem lcR_sepd (h1 : ∀ a', (pk a').length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk a', q < P)
    (hsep : ∃ (Sep : ℕ → Fin (Sec7.gd (BCol.dat B T x y a r W z Act P) cat N) → Fin (Sec7.gd (BCol.dat B T x y a r W z Act P) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' c) a r (bG (BCol.dat B T x y a r W z Act P) cat N)
        (Sec7.fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N)
        (fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (BCol.dat B T x y a r W z Act P) Γ.1) Sep BΦ W' τ M₀) :
    ∃ (Sep : ℕ → Fin (lcR Gr N b' c lf i θ pk).d → Fin (lcR Gr N b' c lf i θ pk).d → Prop) (B₁ W₁ τ Dr : ℝ), ∀ q,
      Sepd a r (lcR Gr N b' c lf i θ pk).birthΦ (lcR Gr N b' c lf i θ pk).φΦ (lcR Gr N b' c lf i θ pk).αΦ ((lcR Gr N b' c lf i θ pk).bm q)
        (lcR Gr N b' c lf i θ pk).Use Sep B₁ W₁ τ Dr := by
  obtain ⟨Sep, BΦ, W', τ, M₀, hS⟩ := hsep
  refine ⟨Sep, BΦ, W', τ, M₀, fun q => ?_⟩
  exact gz_sepd (T := T) (H := H) (N := N) Gr.hr (bm := fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 (jj lf i)) (pad (pk (eA 𝒜 q)) 0))
    (hS (jj_le lf i) (pad_lt (h1 (eA 𝒜 q)) 0 (Nat.succ_pos _)))

theorem lcR_th {Θ : ℝ} (h2 : ∑ a', ‖θ a'‖ ≤ Θ) : ∑ q, ‖(lcR Gr N b' c lf i θ pk).θ q‖ ≤ Θ :=
  (le_of_eq (Equiv.sum_comp (eA 𝒜) fun a' => ‖θ a'‖)).trans h2

theorem lcR_bm (q : Fin (lcR Gr N b' c lf i θ pk).nA) (G : Gz T H N b' c) (h : ℕ) (m : ℤ) :
    (lcR Gr N b' c lf i θ pk).bm q G h (m / 2) ⊆ (lcR Gr N b' c lf i θ pk).bm q G (h + 1) m :=
  gat_inh (cz_step _ _) N (Sec7.msk_inh Gr N i (.ball G.1.1 (jj lf i)) (pad (pk (eA 𝒜 q)) 0)) h m

theorem lcR_mk (q : Fin (lcR Gr N b' c lf i θ pk).nA) (j h : ℕ) (m : ℤ) :
    (lcR Gr N b' c lf i θ pk).mkf q j h (m / 2) ⊆ (lcR Gr N b' c lf i θ pk).mkf q j (h + 1) m := Sec7.msk_inh Gr N i _ _ h m

end Rolling

/-! ### The slots of an attempt -/

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- The localization of the slot `s` of an attempt, if it is rolling. -/
abbrev atR (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' c : ℕ) (lf : Leaf) (s : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) : LocIn (cellLeft L Q) (L.scale Q.1) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c) :=
  lcR (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) Gr N b' c lf s θ pk

/-- **The inputs of a rolling slot** by depth, with no private coordinates. -/
def roU (L : GridLattice) (V Q : GridCell) (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
    (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (p : Fin 3) (d : ℕ) (s : Fin 4) (h : ℕ) : LV d (cellLeft L Q) (L.scale Q.1) :=
  emt d (cellLeft L Q) (L.scale Q.1) (glu (cellLeft L Q) (L.scale Q.1) h fun u =>
    arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q))

include hs in
/-- The budget of the inputs of a rolling slot. -/
theorem roU_sum (hQ : cellInterval L Q ⊆ cellInterval L V) (hGQ : wo L V Q ∈ G) {s : Fin 4} (hr : rl p (σ.symm s)) (d : ℕ) (Sd : Finset ℕ) (A : ℕ → Set ℤ) :
    ∑ h ∈ Sd, ‖Cu d (cellLeft L Q) (L.scale Q.1) h (A h) (roU L V Q σ f G M M' L₂ L₃ K p d s h)‖ ^ 2 ≤ K * L.scale Q.1 :=
  att_roll hs hr hQ hGQ Sd A d

include hs in
/-- The size of the inputs of a rolling slot at a use. -/
theorem roU_cell (hQ : cellInterval L Q ⊆ cellInterval L V) {s : Fin 4} (hr : rl p (σ.symm s)) (d : ℕ) {h : ℕ} {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hG : wd h m ++ wo L V Q ∈ G) :
    ‖Cu d (cellLeft L Q) (L.scale Q.1) h {m} (roU L V Q σ f G M M' L₂ L₃ K p d s h)‖ ^ 2 ≤ 4 * gs (L.scale Q.1) h := by
  refine roll_sup (L.scale_pos Q.1) (fun u => Sec7.roll_mem hs hr _ _ _) h hm d ?_
  obtain ⟨g1, g2⟩ := ca_below hQ (wd h m)
  have k := att_roll_two hs hr hG
  unfold LocalFit.nw at k ⊢
  rw [g1, g2]
  exact k

/-- **The whole outputs of the four slots** for the refined groups. -/
def vA (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' : ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (s : Fin 4) (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) :
    LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1) :=
  if rl p (σ.symm s) then (atR Gr N b' lf.col lf s (θ s) (pk s)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ s) Γ h else atV Gr N b' lf.col lf s (θ s) (pk s) Γ h

/-- The number of the groups of a tag. -/
abbrev nb (d1 m₀ K : ℕ) : ℕ := dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2

/-- **The contribution of a leaf at a cell of the attempt.** -/
theorem part_eq (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀) (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q)
    (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (hbad : ∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) {N : ℕ}
    {I : GridCell} (hI : I ∈ S) (hr : wo L Q I ∈ ret (wT L S Q) 𝒟) (hN : dw Q I ≤ N) (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ}
    {pk : ∀ i, 𝒜 i → List ℕ} (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P)
    (h3 : ∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) :
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).part (wo L Q I) (cat (wo L Q I)) lf =
      ∑ Γ ∈ univ.filter (fun Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) lf.col =>
          AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))),
        fourLinearLocalForm (L.scale I.1) (w I) fun s => ph (vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I)) := by
  have hIQ := hSQ I hI
  have hm : gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I) ∈ Finset.Ico (0 : ℤ) (2 ^ dw Q I) := Finset.mem_Ico.2 (index_range hIQ)
  have hword : wd (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ++ wo L V Q ∈ G := Sec7.att_word hs hQ hSS hSQ hr
  have hW : VonNeumann.Admissible (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I)) (Sec10.DK C0) (wW L Q S w (wo L Q I)) := by
    rw [ca_wo hIQ, cr_wo hIQ, wW_eq hSQ hI]
    exact adm_cell hc0 hC0 (hs.adm I (hSS hI))
  have hvl : ∀ u, ((atB hs Q).vl u).length ≤ nV (Hs m₀ K) := fun u =>
    (BCol.vl_len _ fun i => (Sec10.lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans
      (hs.data.len (σ.symm i) (u ++ wo L V Q))).trans (Nat.le_succ _)
  have hF := fun s => attz_glob hs hQ hd p X₁ X₂ 𝒟 Gr hN hm hword s
  have k := leaf_ref (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) Gr rfl (Sec7.att_size hs d1) hvl hN hm hr
    (hbad _ hr) (D₀ := Sec10.DK C0) hW lf h1 h3 (fun s => rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s))
      (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I)) hF
    (fun s Γ => vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I)) (fun s Γ hC => by
      by_cases hrl : rl p (σ.symm s)
      · have e1 : vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I) =
            (atR Gr N (nb d1 m₀ K) lf.col lf s (θ s) (pk s)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ s) Γ (dw Q I) := if_pos hrl
        have e2 : rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s)) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I) =
            roU L V Q σ f G M M' L₂ L₃ K p _ s (dw Q I) := if_pos hrl
        rw [e1, e2]
        exact lr_out Gr hN hm lf s (θ s) (pk s) (roU L V Q σ f G M M' L₂ L₃ K p _ s) hC
      · have e1 : vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I) = atV Gr N (nb d1 m₀ K) lf.col lf s (θ s) (pk s) Γ (dw Q I) := if_neg hrl
        have e2 : rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s)) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I) =
            xsF (Sec7.hG Gr N) (atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N s) (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) (dw Q I) := if_neg hrl
        rw [e1, e2]
        exact Sec7.lc_out Gr hN hm lf s (θ s) (pk s) (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) hC)
  refine Eq.trans k (sum_congr rfl fun Γ _ => ?_)
  rw [← HI_eq_fourLinear]
  show LocalForm.HI (cr (L.scale Q.1) (wo L Q I)) (wW L Q S w (wo L Q I)) _ = _
  rw [cr_wo hIQ, wW_eq hSQ hI]
  rfl

/-! ### Visible and invisible uses -/

/-- **A use is visible** if some matched mask of the frozen cell of its block is present. -/
def vis (P Hed Kd : ℕ) (S : Finset GridCell) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    (cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))) (N b' : ℕ) (lf : Leaf) (Kb : ℕ)
    (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) (m : ℤ) : Prop :=
  ∃ j : Fin 4, (mtG (atB hs Q) X₁ X₂ (cellLeft L Q) (L.scale Q.1) (wW L Q S w) (Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p)
    (ret (wT L S Q) 𝒟) P cat N b' lf.col j (jj lf j) Γ ((stdS Kb).ub (stdB Kb h))
      (gi (cellLeft L Q) (L.scale Q.1) ((stdS Kb).ub (stdB Kb h)) (lpt (cellLeft L Q) (L.scale Q.1) h m))).Nonempty

/-- The uses of the leaf in the depths `Sd`, the visible ones (`o` true) or the invisible ones. -/
def acO (P Hed Kd : ℕ) (S : Finset GridCell) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    (cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))) (N b' : ℕ) (lf : Leaf) (Kb : ℕ) (Sd : Finset ℕ) (o : Bool)
    (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) (m : ℤ) : Prop :=
  h ∈ Sd ∧ AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ h m ∧ (vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Γ h m ↔ o = true)

/-- **The contribution of the leaf as a sum over visible and invisible uses.** -/
theorem part_split {N b' Kb : ℕ} {lf : Leaf} {Sd : Finset ℕ} {I : GridCell} (hIQ : cellInterval L I ⊆ cellInterval L Q) (hI : dw Q I ∈ Sd)
    (z : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → GridCell → ℂ) :
    ∑ Γ ∈ univ.filter (fun Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col =>
        AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))), z Γ I =
      gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Sd true)) z I +
        gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Sd false)) z I := by
  have hm : gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I) ∈ Finset.Ico (0 : ℤ) (2 ^ dw Q I) := Finset.mem_Ico.2 (index_range hIQ)
  have hcel : cel L Q (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) = I := by
    obtain ⟨h1, h2⟩ := wo_cel (L := L) (Q := Q) hm
    exact Sec10.wo_inj h1 hIQ h2
  have key : ∀ (o : Bool) Γ, I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Sd o) Γ ↔
      AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ∧
        (vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ↔ o = true) := by
    intro o Γ
    constructor
    · intro h
      obtain ⟨s, _, c, _, hA, e⟩ := mem_useC.1 h
      obtain ⟨e1, e2⟩ := cel_inj (e.trans hcel.symm)
      rw [← e2, ← e1]
      exact hA.2
    · intro h
      exact mem_useC.2 ⟨_, hI, _, hm, ⟨hI, h.1, h.2⟩, hcel⟩
  rw [sum_filter]
  unfold gsm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun Γ _ => ?_
  by_cases hA : AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))
  · rw [if_pos hA]
    by_cases hv : vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))
    · rw [if_pos ((key true Γ).2 ⟨hA, iff_of_true hv rfl⟩), if_neg fun h => Bool.false_ne_true (((key false Γ).1 h).2.1 hv), add_zero]
    · rw [if_neg fun h => hv (((key true Γ).1 h).2.2 rfl), if_pos ((key false Γ).2 ⟨hA, iff_of_false hv Bool.false_ne_true⟩), zero_add]
  · rw [if_neg hA, if_neg fun h => hA ((key true Γ).1 h).1, if_neg fun h => hA ((key false Γ).1 h).1, add_zero]

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The square budgets of the sides at their uses

* `bU_sum` — the sum over the groups, the blocks and the uses of a block as a sum over the actual depths and cells;
* **`uen_roll`** — the condition `UEn` of Proposition 7.5 for a rolling slot;
* **`uen_basic`** — the condition `UEn` for the sides of a basic slot;
* `off_real` — the energy of the errors of the lifts as a real number.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd Cu uS uS_meas VarB SideC Blocks Ov)
open Near (Ok2 cel dpt dpt_cel)
open Sec7 (emt)
open scoped Classical ENNReal

noncomputable section

section Sums

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-- **The uses of all blocks**, by depth and cell. -/
theorem bU_sum (f : 𝒢 × Fin nB → GridCell → ℝ) : ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, f p I =
    ∑ g, ∑ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => Ac g s c), ∑ i : Fin nB, if stdB K s = i then f (g, i) (cel L Rt s c) else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  have h1 : ∀ i : Fin nB, ∑ I ∈ bU L Rt S Ac K (g, i), f (g, i) I = ∑ I ∈ useC L Rt S Ac g, if stdB K (dpt Rt I) = i then f (g, i) I else 0 := fun i =>
    sum_filter _ _
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  unfold useC
  rw [sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [sum_image fun c _ c' _ h => (cel_inj h).2]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    rw [dpt_cel]
  · intro s _ s' _ hne
    refine disjoint_left.2 fun I h2 h3 => hne ?_
    obtain ⟨c, _, e⟩ := mem_image.1 h2
    obtain ⟨c', _, e'⟩ := mem_image.1 h3
    exact (cel_inj (e.trans e'.symm)).1

/-- The condition `UEn` from a bound of the real sum. -/
theorem uen_of {d : ℕ} {F : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {B : ℝ}
    (h : ∑ g, ∑ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => Ac g s c), ∑ i : Fin nB,
      (if stdB K s = i then ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (F g i s)‖ ^ 2 else 0) ≤ B * L.scale Rt.1) : UEn Rt S Ac K F B := by
  have k := bU_sum (L := L) (Rt := Rt) (S := S) (Ac := Ac) (K := K) (nB := nB) fun p I => ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
    {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2
  have e : ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2 ≤ B * L.scale Rt.1 := by
    refine (le_of_eq (k.trans ?_)).trans h
    refine sum_congr rfl fun g _ => sum_congr rfl fun s _ => sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    show (if stdB K s = i then ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt (cel L Rt s c))
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt (cel L Rt s c)) (cellLeft L (cel L Rt s c))} (F g i (dpt Rt (cel L Rt s c)))‖ ^ 2 else 0) = _
    rw [dpt_cel, (Near.cel_iff L Rt s c _).1 (left_mem L _)]
  unfold UEn
  have e2 : ∀ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) = ENNReal.ofReal (∑ I ∈ bU L Rt S Ac K p,
        ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) :=
    fun p => (ENNReal.ofReal_sum_of_nonneg fun I _ => sq_nonneg _).symm
  rw [sum_congr rfl fun p _ => e2 p, ← ENNReal.ofReal_sum_of_nonneg fun p _ => sum_nonneg fun I _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal e

/-- One block index at most. -/
theorem blk_one (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∑ i : Fin nB, (if stdB K s = i then x else 0) ≤ x := by
  by_cases h : stdB K s < nB
  · rw [sum_eq_single (⟨stdB K s, h⟩ : Fin nB) (fun i _ hi => if_neg fun e => hi (Fin.ext e.symm)) fun h' => absurd (mem_univ _) h', if_pos rfl]
  · refine le_trans (le_of_eq (sum_eq_zero fun i _ => if_neg fun e => h ?_)) hx
    rw [e]
    exact i.2

/-- The energies on the cells of the uses of one depth. -/
theorem use_cells {d : ℕ} {l w : ℝ} {g : 𝒢} (s : ℕ) (T : Finset ℤ) (F : LV d l w) :
    ∑ c ∈ T.filter (fun c => Ac g s c), ‖Cu d l w s {c} F‖ ^ 2 ≤ ‖Cu d l w s {c | Ac g s c} F‖ ^ 2 := by
  rw [sum_filter]
  exact cu_cells s {c | Ac g s c} T F

/-- **A side which does not depend on the block**, in particular a rolling slot. -/
theorem uen_roll {d : ℕ} {F : 𝒢 → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {B : ℝ}
    (h : ∑ g, ∑ s ∈ S, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c | Ac g s c} (F g s)‖ ^ 2 ≤ B * L.scale Rt.1) :
    UEn Rt S Ac K (fun g (_ : Fin nB) s => F g s) B := by
  refine uen_of ((sum_le_sum fun g _ => sum_le_sum fun s _ => ?_).trans h)
  exact (sum_le_sum fun c _ => blk_one s (sq_nonneg _)).trans (use_cells s _ (F g s))

end Sums

/-! ### Basic slots -/

section Basic

variable {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ}
  {nB : ℕ} {S : Finset ℕ}

/-- **The sides of a basic slot.** -/
theorem uen_basic {𝔩 : LiftIn d' (cellLeft L Rt) (L.scale Rt.1) 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (LO : 𝔩.Ok H j b) {er : ℝ} (her : 0 ≤ er)
    (hEr : ∑ g, ∑ s ∈ S, 𝔩.off p.K 𝔦.Ac g s ≤ ENNReal.ofReal (er * L.scale Rt.1)) :
    UEn Rt S 𝔦.Ac p.K (sideV (nB := nB) 𝔩 H j) (2 * (eFz p b + p.K * (2 * (er + eSd p b)))) := by
  have hw := L.scale_pos Rt.1
  have hK := (Inp.K_facts H.O).1
  obtain ⟨A, hA⟩ : ∃ A : 𝒢 → ℕ → LV 𝔩.d (cellLeft L Rt) (L.scale Rt.1), A = fun g s => 𝔩.own g s - 𝔩.fz p.K g s := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : 𝒢 → ℕ → LV 𝔩.d (cellLeft L Rt) (L.scale Rt.1), E = fun g i => emt 𝔩.d (cellLeft L Rt) (L.scale Rt.1) (linF 𝔩 H j g i) := ⟨_, rfl⟩
  have a1 : ∑ g, ∑ s ∈ S, ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 ≤ eFz p b * L.scale Rt.1 := by
    rw [hA]
    exact fz_total LO
  have a2 : ∑ g, ∑ i : Fin nB, ‖E g i‖ ^ 2 ≤ 2 * (er * L.scale Rt.1 + eSd p b * L.scale Rt.1) := by
    rw [hE]
    exact lin_energy LO (mul_nonneg her hw.le) hEr
  -- one use
  have k1 : ∀ g s c, ∑ i : Fin nB, (if stdB p.K s = i then ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (sideV 𝔩 H j g i s)‖ ^ 2 else 0) ≤
      2 * (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (A g s)‖ ^ 2 + ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (E g (stdB p.K s))‖ ^ 2) := by
    intro g s c
    refine (sum_le_sum fun i _ => ?_).trans (blk_one (K := p.K) (nB := nB) s (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    by_cases h : stdB p.K s = i
    · rw [if_pos h, if_pos h]
      have e : sideV 𝔩 H j g i s = A g s + E g (stdB p.K s) := by
        rw [hA, hE]
        show (𝔩.own g s - 𝔩.own g ((stdS p.K).ub i)) + emt 𝔩.d _ _ (linF 𝔩 H j g i) = (𝔩.own g s - 𝔩.own g ((stdS p.K).ub (stdB p.K s))) + _
        rw [h]
      rw [e, map_add]
      have h2 := norm_add_le (Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (A g s)) (Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (E g (stdB p.K s)))
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (A g s)‖ - ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (E g (stdB p.K s))‖)]
    · rw [if_neg h, if_neg h]
  have hbk := stdB_ok hK H.S1 H.S2
  -- the linear parts, over the depths of the blocks
  have k2 : ∀ g, ∑ s ∈ S, ‖E g (stdB p.K s)‖ ^ 2 ≤ p.K * ∑ i : Fin nB, ‖E g i‖ ^ 2 := by
    intro g
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, φ = fun (i : ℕ) => ‖E g i‖ ^ 2 := ⟨_, rfl⟩
    have h0 : ∀ i, 0 ≤ φ i := fun i => by
      rw [hφ]
      exact sq_nonneg _
    have h1 : ∑ s ∈ S, φ (stdB p.K s) ≤ p.K * ∑ i ∈ range nB, φ i := by
      rw [← sum_fiberwise_of_maps_to (g := stdB p.K) (t := range nB) (fun s hs => mem_range.2 (hbk.lt s hs)) fun s => φ (stdB p.K s), mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h4 : ∀ s ∈ S.filter (fun s => stdB p.K s = i), φ (stdB p.K s) = φ i := fun s hs => congrArg φ (mem_filter.1 hs).2
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (blk_card hK H.S1 i)) (h0 i)
    rw [← Fin.sum_univ_eq_sum_range φ nB] at h1
    rw [hφ] at h1
    exact h1
  refine uen_of ?_
  have k3 : ∀ g, ∀ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => 𝔦.Ac g s c), ∑ i : Fin nB,
      (if stdB p.K s = i then ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (sideV 𝔩 H j g i s)‖ ^ 2 else 0) ≤
        2 * (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 + ‖E g (stdB p.K s)‖ ^ 2) := by
    intro g s _
    refine (sum_le_sum fun c _ => k1 g s c).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (use_cells s _ (A g s)) (cu_all s _ (E g (stdB p.K s)))) zero_le_two
  refine (sum_le_sum fun g _ => sum_le_sum fun s hs => k3 g s hs).trans ?_
  have k4 : ∑ g, ∑ s ∈ S, 2 * (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 + ‖E g (stdB p.K s)‖ ^ 2) =
      2 * (∑ g, ∑ s ∈ S, ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 + ∑ g, ∑ s ∈ S, ‖E g (stdB p.K s)‖ ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_add_distrib, mul_sum]
  have k5 : ∑ g, ∑ s ∈ S, ‖E g (stdB p.K s)‖ ^ 2 ≤ p.K * (2 * (er * L.scale Rt.1 + eSd p b * L.scale Rt.1)) := by
    refine (sum_le_sum fun g _ => k2 g).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)
  rw [k4]
  refine (mul_le_mul_of_nonneg_left (add_le_add a1 k5) zero_le_two).trans (le_of_eq ?_)
  ring

end Basic

namespace MSrc

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc l w 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ)
  {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ} {j : Fin 4}

/-- The energy of the errors of the lifts per unit length. -/
def eOf (Dm : ℕ) (WΦ δc κ : ℝ) (b : LBud) (Mt : ℕ) : ℝ := 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * Mt))

theorem off_real (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (hF : InpB 𝔪 Ac j b.Φ) {Mt : ℕ}
    (hM : ∀ x ∈ Ro l w, ∑ g, (S.filter fun s => Ac g s (gi l w s x)).card ≤ Mt) {κ : ℝ} (hκ : 1 ≤ κ) (hO : OfsOk 𝔪 p.K S Ac j κ) :
    0 ≤ eOf Dm WΦ δc κ b Mt ∧ ∑ g, ∑ s ∈ S, (lift H j).off p.K Ac g s ≤ ENNReal.ofReal (eOf Dm WΦ δc κ b Mt * w) := by
  have hw := H.w0
  have hW := WΦ_nonneg H
  have h1 := usE_le H L (fun g s c h => (HM.rg g s c h).2) HM.S1 hF hM
  have hκ0 : 0 ≤ 1 / κ := one_div_nonneg.2 (zero_le_one.trans hκ)
  have hδ : 0 ≤ δc ^ 2 * WΦ * Dm := mul_nonneg (mul_nonneg (sq_nonneg _) hW) (Nat.cast_nonneg _)
  have hAz := azB_nonneg H L.Φ0
  refine ⟨mul_nonneg zero_le_two (mul_nonneg (add_nonneg hκ0 hδ) (mul_nonneg hAz (Nat.cast_nonneg _))), (off_total H hW hO).trans ?_⟩
  have e : eOf Dm WΦ δc κ b Mt * w = 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * (Mt * w))) := by
    unfold eOf
    ring
  rw [e, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (add_nonneg hκ0 hδ), ENNReal.ofReal_add hκ0 hδ]
  exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _) 2

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# Counts and choices for a leaf of an attempt

* `roS` — the rolling slot of a pattern;
* `act_cnt`, `gr_cnt`, **`mt_bd`** — the number of the uses at a point is at most the number of the active depths times the number of the groups;
* `vol_use` — the total length of the unions of the uses;
* `roll_en` — the energies of the outputs of a rolling slot;
* `dr_mono` — the depth range of a smaller set.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero
open Mask (GroupData)
open Side (Sepd Cu)
open Near (cel)
open Sec6 (pw TreeP)
open Sec7 (Gz AcZ acz_uniq)
open Sec10 (rl)
open Catalog (actc Dat)
open scoped Classical ENNReal

noncomputable section

/-! ### The rolling slot -/

/-- The slot of the rolling role of a pattern, if there is one. -/
def roS (p : Fin 3) (σ : Equiv.Perm (Fin 4)) : Option (Fin 4) := if p = 1 then some (σ 2) else if p = 2 then some (σ 3) else none

theorem roS_iff (p : Fin 3) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) : roS p σ = some k ↔ rl p (σ.symm k) := by
  have e : ∀ i, (σ i = k ↔ σ.symm k = i) := fun i => ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  unfold roS rl
  by_cases h1 : p = 1
  · have h2 : p ≠ 2 := by
      rw [h1]
      decide
    rw [if_pos h1, Option.some.injEq, e]
    exact ⟨fun h => Or.inl ⟨h, h1⟩, fun h => h.elim (fun h => h.1) fun h => absurd h.2 h2⟩
  · by_cases h2 : p = 2
    · rw [if_neg h1, if_pos h2, Option.some.injEq, e]
      exact ⟨fun h => Or.inr ⟨h, h2⟩, fun h => h.elim (fun h => absurd h.2 h1) fun h => h.1⟩
    · rw [if_neg h1, if_neg h2]
      exact ⟨nofun, fun h => h.elim (fun h => absurd h.2 h1) fun h => absurd h.2 h2⟩

/-! ### Counts -/

theorem act_cnt {a r : ℝ} (hr : 0 < r) (Act : Set (List Bool)) (x : ℝ) : ∀ n : ℕ, ((range (n + 1)).filter fun s => pw a r s x ∈ Act).card ≤ actc Act (pw a r n x)
  | 0 => by
    show _ ≤ (if ([] : List Bool) ∈ Act then 1 else 0)
    by_cases h : ([] : List Bool) ∈ Act
    · rw [if_pos h]
      exact (card_filter_le _ _).trans (le_of_eq (card_range 1))
    · rw [if_neg h]
      refine le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs hp => h ?_))
      have h1 : s = 0 := by
        have := mem_range.1 hs
        omega
      subst h1
      exact hp
  | n + 1 => by
    have e : pw a r (n + 1) x = decide (gi a r (n + 1) x % 2 = 1) :: pw a r n x := by
      show decide (gi a r (n + 1) x % 2 = 1) :: wd n (gi a r (n + 1) x / 2) = decide (gi a r (n + 1) x % 2 = 1) :: wd n (gi a r n x)
      rw [gi_half hr n x]
    have ih := act_cnt (a := a) hr Act x n
    have h1 : ((range (n + 1 + 1)).filter fun s => pw a r s x ∈ Act).card ≤
        (if pw a r (n + 1) x ∈ Act then 1 else 0) + ((range (n + 1)).filter fun s => pw a r s x ∈ Act).card := by
      rw [card_filter, card_filter, sum_range_succ]
      exact le_of_eq (add_comm _ _)
    refine h1.trans ?_
    rw [e]
    exact add_le_add le_rfl ih

section Groups

variable {κ 𝒱 : Type*} {D : Dat κ 𝒱 (ℕ × GroupData)} {T : TreeP} {H N b' c : ℕ}

/-- The refined groups active at a cell are at most as many as the groups there. -/
theorem gr_cnt {Ac : Gz T H N b' c → ℕ → ℤ → Prop} (hAc : ∀ G s m, Ac G s m → AcZ D G s m) (s : ℕ) (m : ℤ) :
    (univ.filter fun G => Ac G s m).card ≤ (D.gr (wd s m)).card := by
  refine card_le_card_of_injOn (fun G => G.1.1) (fun G hG => ?_) fun G hG G' hG' e => ?_
  · exact mem_coe.2 (hAc G s m (mem_filter.1 (mem_coe.1 hG)).2).2.2.1
  · exact acz_uniq G G' s m (hAc G s m (mem_filter.1 (mem_coe.1 hG)).2) (hAc G' s m (mem_filter.1 (mem_coe.1 hG')).2) e

/-- **The multiplicity of the uses.** -/
theorem mt_bd {a r : ℝ} (hr : 0 < r) {Ac : Gz T H N b' c → ℕ → ℤ → Prop} (hAc : ∀ G s m, Ac G s m → AcZ D G s m) {M Nv : ℕ} (hM : ∀ u, actc D.Act u ≤ M)
    (hNv : ∀ u ∈ D.Act, (D.gr u).card ≤ Nv) (Sd : Finset ℕ) (x : ℝ) : ∑ G, (Sd.filter fun s => Ac G s (gi a r s x)).card ≤ Nv * M := by
  have h1 : ∑ G, (Sd.filter fun s => Ac G s (gi a r s x)).card = ∑ s ∈ Sd, (univ.filter fun G => Ac G s (gi a r s x)).card := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∀ s ∈ Sd, (univ.filter fun G => Ac G s (gi a r s x)).card ≤ if pw a r s x ∈ D.Act then Nv else 0 := by
    intro s _
    by_cases h : pw a r s x ∈ D.Act
    · rw [if_pos h]
      exact (gr_cnt hAc s _).trans (hNv _ h)
    · rw [if_neg h]
      exact le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun G _ hG => h (hAc G s _ hG).2.1))
  rw [h1]
  refine (sum_le_sum h2).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left Nv (le_trans (card_le_card fun s hs => ?_) ((act_cnt (a := a) hr D.Act x (Sd.sup id)).trans (hM _)))
  obtain ⟨h3, h4⟩ := mem_filter.1 hs
  exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) h3)), h4⟩

end Groups

/-! ### Lengths and energies -/

section Lengths

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-- **The total length of the unions of the uses** of all groups and blocks. -/
theorem vol_use {Mt : ℕ} (hM : ∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) :
    ∑ q : 𝒢 × Fin nB, volume (⋃ I ∈ bU L Rt S Ac K q, cellInterval L I) ≤ ENNReal.ofReal (Mt * L.scale Rt.1) := by
  have h1 : ∀ q : 𝒢 × Fin nB, volume (⋃ I ∈ bU L Rt S Ac K q, cellInterval L I) ≤ ENNReal.ofReal (∑ I ∈ bU L Rt S Ac K q, L.scale I.1) := by
    intro q
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ => (L.scale_pos I.1).le]
    exact sum_congr rfl fun I _ => ShortBlock.cell_vol L I
  refine (sum_le_sum fun q _ => h1 q).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => sum_nonneg fun I _ => (L.scale_pos I.1).le]
  refine ENNReal.ofReal_le_ofReal ((le_of_eq (bU_sum (K := K) (nB := nB) fun _ I => L.scale I.1)).trans (le_trans ?_ (use_len (L.scale_pos Rt.1) hM)))
  refine sum_le_sum fun g _ => sum_le_sum fun s _ => ?_
  rw [← sum_filter]
  refine sum_le_sum fun c _ => (blk_one s (L.scale_pos _).le).trans (le_of_eq ?_)
  exact cel_scale L Rt s c

theorem dr_mono {S₀ T : Finset GridCell} {N : ℕ} (h : CellDepthRange S₀ N) (hT : T ⊆ S₀) : CellDepthRange T N := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun I hI => hn I (hT hI)⟩

end Lengths

/-- **The energies of the outputs of a rolling slot** at the uses. -/
theorem roll_en {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔏 : LocIn l w 𝒢} {U : ℕ → LV 𝔏.d l w} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} (hw : 0 < w)
    (hmk : ∀ a j h m, 𝔏.mkf a j h (m / 2) ⊆ 𝔏.mkf a j (h + 1) m)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm) {Θ : ℝ}
    (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c) {Q : ℝ} (hQ : ∑ s ∈ S, ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 ≤ Q) :
    ∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2 ≤ 2 * Θ ^ 2 * Q := by
  obtain ⟨Sep, B, W, τ, Dm, hS⟩ := hS
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 : ∀ s, ∑ g, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2 ≤ 2 * Θ ^ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := by
    intro s
    refine (roll_bess 𝔏.hΦ hw 𝔏.θ hmk hS 𝔏.u (U s) s (E := fun g => {c | Ac g s c}) (fun g c hc => hU g s c hc) (A := actC Ac s)
      fun g c hc => ⟨g, hc⟩).trans ?_
    have h4 : 0 ≤ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hθ 2) h4).trans (le_of_eq ?_)
    ring
  rw [sum_comm]
  refine (sum_le_sum fun s _ => h2 s).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hQ (mul_nonneg zero_le_two (sq_nonneg _))

end

end TrilinearHilbert.Manuscript.Core

/-!
# The visible uses of one leaf of an attempt

* `atS` — the source of the mode construction for a leaf of an attempt;
* `eBa`, `eEa` — the constants of the square budgets of the sides;
* **`att_vis`** — `msrc_leaf` and `att_hpair` together: the estimate of the cell sums over the visible uses of one leaf.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget srch jj)
open Side (Cu SideC nst Sepd)
open TagGraph (TagT)
open LocalFit (ca cr cr_pos)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok Spl L72 nb19 cost3 bx4 pb gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt Grow lnn Gz Gc Czg CrtZ AcZ cB bG wG msk Crt srcG)
open Chart (Atom)
open Sec10 (SegSet wo wT dw wW rl Hs Ys)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- **The source of the mode construction** for the leaf `lf` of an attempt. -/
abbrev atS (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' : ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N))
    (at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1))
    (ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ) :
    Src (cellLeft L Q) (L.scale Q.1) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) :=
  srcG (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) (cat := cat)
    (fun j => atL Gr N b' lf.col lf j (θ j) (pk j)) (fun _ => rfl) i₀ (fun j => jj lf j) at₁ ρ

end Attempt

/-- The offsets of `ofs_src` satisfy the condition, for sources. -/
theorem ofs_okS {l w : ℝ} {𝒢 : Type*} {𝔰 : Src l w 𝒢} {gau : ∀ g, Gau (𝔰.dg g)} {ex : Adr (fun j => (𝔰.loc j).d) 𝒢 𝔰.N → FExp} {α₀ κ : ℝ}
    {K : ℕ} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}
    (hg : ∀ g, (gau g).z = 𝔰.z g ∧ (gau g).ρ = 𝔰.ρ g ∧ (gau g).δ = dlt κ (𝔰.dg g))
    (hρ : ∀ g j, ∫⁻ y, ENNReal.ofReal (dfc (dlt κ (𝔰.dg g)) (𝔰.ρ g j) fun i => (𝔰.z g).θ i * y) * (𝔰.loc j).den K S Ac g y ≤
      ENNReal.ofReal (1 / κ) * ∫⁻ y, (𝔰.loc j).den K S Ac g y) (j : Fin 4) : MSrc.OfsOk (𝔰.toM gau ex α₀) K S Ac j κ :=
  MSrc.ofs_ok (𝔪 := 𝔰.toM gau ex α₀) 𝔰.z 𝔰.ρ hg hρ j

/-- The constant of the square budgets of the sides per unit length. -/
def eBa (pI : Inp) (bd : LBud) (Dm : ℕ) (WΦ δc κ : ℝ) (Mt K : ℕ) : ℝ :=
  MSrc.eSide pI bd Dm WΦ δc κ Mt + 2 * (eFz pI bd + pI.K * (2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd))) + 2 * bd.Θ ^ 2 * K

/-- The constant of the energies of the fixed side stacks per unit length. -/
def eEa (pI : Inp) (bd : LBud) (Dm : ℕ) (WΦ δc κ : ℝ) (Mt K : ℕ) : ℝ :=
  2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd) + 5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) + 2 * bd.Θ ^ 2 * K

theorem nEa_mul (R K m : ℕ) (Θ e w : ℝ) : nEa R K m Θ (e * w) = nEa R K m Θ e * w := by
  unfold nEa
  ring

/-- **The estimate of the visible uses of one leaf of an attempt.** -/
theorem att_vis (Dk : ℝ) (K₀ Kn : ℕ) : ∃ (C₁ C₂ Cres : ℝ) (Kh : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧
    ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))},
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) →
    ∀ (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    -- the conditions of the attempt
    (∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) →
    ∀ {Hm : ℝ} {Mz Nv : ℕ} {Dn n₀ Z₀ X : ℝ}, Hm ≤ (atT P Hed Kd hs Q hd).Hm → 0 < Dn →
    (∀ i : Fin 4, ¬ rl p i → (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5 (3 * Hs m₀ K) Mz Nv Dk Dn n₀ Z₀ Hm) →
    Budget K₀ X ((dL d1 (Hs m₀ K)) ^ 30) P (3 * Hs m₀ K) Mz Nv Dn n₀ Z₀ → ∀ {nn : ℕ → ℝ} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn ((dL d1 (Hs m₀ K)) ^ 30 + 4) →
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m₀ K) Nv Dk Dn n₀ X Kn nn cat τ₂ → Vy (3 * Hs m₀ K) →
    ∀ {u₀ : Fin 4} {lf : Leaf}, lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) 1 ((dL d1 (Hs m₀ K)) ^ 30) u₀ none (fun _ => []) →
    -- the averages
    ∀ {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ},
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) → (∀ i, ∑ a, ‖θ i a‖ ≤ 1) →
    (∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) →
    -- the mode construction
    ∀ {N b' : ℕ} {i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)}
      {at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1)}
      {ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ}
      {gau : ∀ g, Gau ((atS Gr N b' lf θ pk i₀ at₁ ρ).dg g)}
      {ex : Adr (fun j => ((atS Gr N b' lf θ pk i₀ at₁ ρ).loc j).d) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (atS Gr N b' lf θ pk i₀ at₁ ρ).N → FExp}
      {α₀ : ℝ} {pI : Inp} {Xg : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Ok pI Xg Df Dm δc WΦ)
      {Sd : Finset ℕ} {nB : ℕ} {bd : LBud},
    (∀ s ∈ Sd, 4 * pI.K ≤ s) → (∀ s ∈ Sd, s < (nB + 4) * pI.K) → (∀ s ∈ Sd, s ≤ N) →
    (∀ j, ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Loc H.w0 pI nB Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j bd (MSrc.azB Dm WΦ bd)) →
    -- the catalogues
    ∀ {Qn Nc : ℕ}, (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → cB 5 (Hs m₀ K) + 1 ≤ bd.D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ bd.D → max (Real.exp K) 1 ≤ bd.D →
    (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    -- the multiplicity and the offsets
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Q) (L.scale Q.1), ∑ g, (Sd.filter fun s =>
      acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s (gi (cellLeft L Q) (L.scale Q.1) s x)).card ≤ Mt) → ∀ {κ : ℝ}, 1 ≤ κ →
    (∀ j, MSrc.OfsOk ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) pI.K Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j κ) →
    -- the numerical conditions of the core estimates
    bd.Φ = 1 → bd.Θ = 2 → bd.ρ = 2 → Cres * ((pI.dm : ℝ) + 1) ^ 2 ≤ pI.cr → Real.sqrt (Dm * WΦ * MSrc.azB Dm WΦ bd) * Df ≤ bd.Bβ → bd.NG * pI.D ≤ bd.NT →
    ∀ {τ ε θ' m t Ac₀ Cp e₁ ηm mo : ℝ} {Dd Kt A₃ : ℕ}, 0 < τ → 0 < ε → 32 * ((8 * (pI.κ ^ 2 * (pI.D * pI.W)) + pI.e₀) * bd.Bβ ^ 2) ≤ τ ^ 2 →
    MSrc.mSup ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) Dm WΦ bd ≤ m → 16 ≤ mo → mo ≤ m → t * eBa pI bd Dm WΦ δc κ Mt K ≤ mo → 4 * Real.sqrt m ≤ Ac₀ →
    aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2) ≤ Ac₀ → cTop pI bd τ Ac₀ ε ≤ Cp →
    16 * (t * eBa pI bd Dm WΦ δc κ Mt K) ≤ Cp → 1 ≤ Cp → (bd.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ' → θ' ≤ 1 / 240 → 0 < ηm → 1 ≤ Kt → 0 ≤ bd.Bβ →
    0 < eBa pI bd Dm WΦ δc κ Mt K → 0 < t → 0 ≤ e₁ → 4 * ε + (20 / t + e₁) < 1 →
    -- the numerical conditions of the terms with two sides
    ∀ {pe q : ℝ} {Cq : ℝ≥0∞}, L72 q c0 C0 4 Cq → 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ pe → pe ≤ 1 → 1 ≤ K → 2 ≤ P → ∀ {nc : ℕ},
    nst (Nat.clog 2 pI.K) (Nat.clog 2 (5 * pI.K)) ≤ nc → ∀ {E Mn tp : ℝ≥0}, E ≠ 0 → 1 ≤ Mn → 1 ≤ tp →
    (∀ β, nc * (nc * nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K)) ≤ ((P : ℝ≥0) : ℝ) * E) →
    nc * (nc * eEa pI bd Dm WΦ δc κ Mt K) ≤ E → (nc : ℝ) * (nc * (Mt : ℝ)) ≤ Mn →
    ∀ {ℓ Ab Pw : ℝ≥0∞},
    (∀ β, (7 * Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) + 3 * (Fintype.card (TT lf (slb β)) * 2)) * (ENNReal.ofReal (L.scale Q.1) / tp) ≤ ℓ) →
    3 * (ENNReal.ofReal (L.scale Q.1) / tp) ≤ ℓ → 6 * ℓ ≤ ENNReal.ofReal (e₁ * L.scale Q.1) →
    (∀ β, (Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) * nb19 q c0 C0 pI.K N₁ Cq (ENNReal.ofReal 4) (P : ℝ≥0) E Mn tp +
      (ENNReal.ofReal (epsC lf (slb β) P (Real.exp (-X)) τ₂ (√(Dn * nn ((dL d1 (Hs m₀ K)) ^ 30 + 4))) (√(Dn * qp Kh X)) (Ys m₀ K)) +
        Fintype.card (TT lf (slb β)) * ENNReal.ofReal η) * (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K) * ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (L.scale Q.1) ≤ Ab) →
    (∀ β, (Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) * cost3 pe tp (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
          ((ENNReal.ofReal 4 + pI.K) * ENNReal.ofReal (bdC bd.D (lnn lf (slb β)) pI.K P)) +
      (Fintype.card (TT lf (slb β)) * 2) * cost3 pe tp (ENNReal.ofReal (kernelBound C0) * 4 ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal K)) * ENNReal.ofReal (L.scale Q.1) ≤ Pw) →
    cost3 pe tp (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
      (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) * ENNReal.ofReal (L.scale Q.1) ≤ Pw →
    ∀ T ⊆ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true)),
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (4 * ε + (20 / t + e₁)) * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal ηm)
        ‖gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true)) (fun g I => fourLinearLocalForm (L.scale I.1) (w I)
          fun k => ph (vA Gr N b' lf θ pk k g (dpt Q I))) I‖ₑ ≤
        ENNReal.ofReal (b4 pI C₁ C0 θ' ηm Cp τ Ac₀ (aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)) bd.Bβ Kt Dd Mt * L.scale Q.1) +
          4 * ENNReal.ofReal (b3 pI C₂ C0 θ' ηm Cp τ Ac₀ (4 * Real.sqrt m) (aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)) bd.Bβ A₃ Dd Mt *
            L.scale Q.1) +
          (6 * Ab + ENNReal.ofReal ηm ^ (1 - pe) * (6 * Pw + 11 * cost3 pe (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
              (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) * ENNReal.ofReal (L.scale Q.1))) := by
  obtain ⟨C₁, C₂, Cres, g1, g2, g3, ML⟩ := MSrc.msrc_leaf
  obtain ⟨Kh, HP⟩ := att_hpair Dk K₀ Kn
  refine ⟨C₁, C₂, Cres, Kh, g1, g2, g3, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat hQ hGQ hSS hSQ Gr hbad Hm Mz Nv Dn n₀ Z₀ X hHm hDn hOk
    hBud nn τ₂ hτ₂ hnn hMcl v₀ u₀ lf hlf 𝒜 _ θ pk h1 h2 h3 N b' i₀ at₁ ρ gau ex α₀ pI Xg Df Dm δc WΦ H Sd nB bd S1 S2 S3 L0 Qn Nc hQn hNc hD1 hD2 hD3 hsep
    Mt hM κ hκ hO hΦ hΘ hρ hcr hBβ hNT τ ε θ' m t Ac₀ Cp e₁ ηm mo Dd Kt A₃ hτ hε thr hm1 hm2 hmo htE hmA hAA hCp hCpt hCp1 hDd hθ hθ1 hη hKt hB0 hBa ht he₁ he
    pe q Cq h72 hc0 hC0 hq hq1 hK hP nc hnc E Mn tp hE hMn htp kA kB kM ℓ Ab Pw b1 b2 b2' b3' b4' b5 T hT
  have hw := L.scale_pos Q.1
  -- the actual uses
  have a1 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c :=
    fun g s c h => h.2.1
  have a2 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → s ∈ Sd ∧ ∃ c' : ℕ, c' < 2 ^ s ∧ c = c' := by
    intro g s c h
    obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 h.2.1.1
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c1
    refine ⟨h.1, n, ?_, hn⟩
    rw [hn] at c2
    exact_mod_cast c2
  have a3 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c :=
    fun g s c h => Sec7.acz_crt h.2.1
  have a4 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → wd s c ∈ ret (wT L S Q) 𝒟 := fun g s c h => h.2.1.2.1
  have HM := MSrc.mode_ok H (Ac := acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) (nB := nB) S1 S2 a2
  have hKb := (Inp.K_facts H.O).1
  have hlt : ∀ s ∈ Sd, stdB pI.K s < nB := (stdB_ok hKb S1 S2).lt
  -- the inputs
  have hF : ∀ j, MSrc.InpB ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j bd.Φ := by
    intro j
    rw [hΦ]
    exact Sec7.att_inpB hs hQ hSS hSQ (i := σ.symm j) rfl a4
  have LO : ∀ j, (MSrc.lift H j).Ok HM j bd := fun j => MSrc.lift_ok H (L0 j) HM hρ hBβ hNT
  have hoff := fun j => MSrc.off_real H (L0 j) HM (hF j) hM hκ (hO j)
  -- the constants of the sides
  have c0' : 0 ≤ MSrc.eOf Dm WΦ δc κ bd Mt := (hoff 0).1
  have hΦ0 : 0 ≤ bd.Φ := (L0 0).Φ0
  have c1 : 0 ≤ eSd pI bd := eSd_nonneg H.O hΦ0
  have c2 : 0 ≤ eFz pI bd := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hΦ0))
  have c3 : 0 ≤ 2 * bd.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have c4 : 0 ≤ (pI.K : ℝ) := Nat.cast_nonneg _
  have c5 : 0 ≤ 2 * (eFz pI bd + pI.K * (2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd))) :=
    mul_nonneg zero_le_two (add_nonneg c2 (mul_nonneg c4 (mul_nonneg zero_le_two (add_nonneg c0' c1))))
  have c6 : 0 ≤ 5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hΦ0))
  have c7 : 0 ≤ MSrc.eSide pI bd Dm WΦ δc κ Mt := by
    have e : MSrc.eSide pI bd Dm WΦ δc κ Mt = 3 * (eFz pI bd + MSrc.eOf Dm WΦ δc κ bd Mt + pI.K * eSd pI bd) := rfl
    rw [e]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg c2 c0') (mul_nonneg c4 c1))
  have B1 : MSrc.eSide pI bd Dm WΦ δc κ Mt ≤ eBa pI bd Dm WΦ δc κ Mt K := by
    unfold eBa
    linarith
  have B2 : 2 * (eFz pI bd + pI.K * (2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd))) ≤ eBa pI bd Dm WΦ δc κ Mt K := by
    unfold eBa
    linarith
  have B3 : 2 * bd.Θ ^ 2 * (K : ℝ) ≤ eBa pI bd Dm WΦ δc κ Mt K := by
    unfold eBa
    linarith
  have A0 : 0 ≤ eEa pI bd Dm WΦ δc κ Mt K := by
    unfold eEa
    linarith
  -- the rolling slot
  have hSr := fun k => lcR_sepd Gr (h1 k) (hsep k) (θ := θ k)
  have hθr : ∀ k, ∑ a, ‖(atR Gr N b' lf.col lf k (θ k) (pk k)).θ a‖ ≤ bd.Θ := fun k => lcR_th Gr ((h2 k).trans (by
    rw [hΘ]
    norm_num))
  have hbr : ∀ k a Γ h m, (atR Gr N b' lf.col lf k (θ k) (pk k)).bm a Γ h (m / 2) ⊆ (atR Gr N b' lf.col lf k (θ k) (pk k)).bm a Γ (h + 1) m :=
    fun k a Γ h m => lcR_bm Gr a Γ h m
  have hmr : ∀ k a j h m, (atR Gr N b' lf.col lf k (θ k) (pk k)).mkf a j h (m / 2) ⊆ (atR Gr N b' lf.col lf k (θ k) (pk k)).mkf a j (h + 1) m :=
    fun k a j h m => lcR_mk Gr a j h m
  have hQr : ∀ k, rl p (σ.symm k) → ∀ (D : Finset ℕ) (A : ℕ → Set ℤ), ∑ s ∈ D, ‖Cu (atR Gr N b' lf.col lf k (θ k) (pk k)).d (cellLeft L Q) (L.scale Q.1) s (A s)
      (roU L V Q σ f G M M' L₂ L₃ K p (atR Gr N b' lf.col lf k (θ k) (pk k)).d k s)‖ ^ 2 ≤ K * L.scale Q.1 := fun k hk D A => roU_sum (hs := hs) hQ hGQ hk _ D A
  have hUr : ∀ k, rl p (σ.symm k) → ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c →
      ‖Cu (atR Gr N b' lf.col lf k (θ k) (pk k)).d (cellLeft L Q) (L.scale Q.1) s {c}
        (roU L V Q σ f G M M' L₂ L₃ K p (atR Gr N b' lf.col lf k (θ k) (pk k)).d k s)‖ ^ 2 ≤ 4 * gs (L.scale Q.1) s := fun k hk g s c hA =>
    roU_cell (hs := hs) hQ hk _ hA.2.1.1 (Sec7.att_word hs hQ hSS hSQ (a4 g s c hA))
  have hro := roS_iff p σ
  -- the whole outputs
  have hV : ∀ k g s, MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k g s =
      ph (vA Gr N b' lf θ pk k g s) := by
    intro k g s
    by_cases hk : rl p (σ.symm k)
    · have e : vA Gr N b' lf θ pk k g s = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) g s := if_pos hk
      rw [MSrc.vOut_ro H ((hro k).2 hk), e]
      rfl
    · have e : vA Gr N b' lf θ pk k g s = atV Gr N b' lf.col lf k (θ k) (pk k) g s := if_neg hk
      rw [MSrc.vOut_ba H fun h => hk ((hro k).1 h), e]
      rfl
  -- the budgets and the sizes of the sides
  have hE' := MSrc.vSid_bud H HM L0 LO hF (ro := roS p σ) (Λ := fun k => atR Gr N b' lf.col lf k (θ k) (pk k))
    (U := fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) hM hκ hO (fun k _ => hSr k) (fun k _ => hθr k) hmr (fun k g s c h => a3 g s c h) (Qr := K)
    (fun k hk => hQr k ((hro k).1 hk) Sd _) B1 B3
  have hsup := fun k g I (hI : I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) g) =>
    MSrc.vSid_sup H HM L0 LO hF (ro := roS p σ) (Λ := fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (U := fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k)
      (fun k _ => hθr k) hbr hmr (fun k hk => hUr k ((hro k).1 hk)) hm1 (by
        rw [hΘ]
        linarith) (by
        rw [hΘ, hΦ]
        linarith) hmo k g hI
  -- the side functions with fixed vectors
  obtain ⟨Ps, hPs⟩ : ∃ Ps : ∀ _ : Fin 4, Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → Fin nB → ℕ →
      LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1), Ps = fun k => if rl p (σ.symm k) then
        fun g _ s => (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) g s else sideV (nB := nB) (MSrc.lift H k) HM k := ⟨_, rfl⟩
  have pR : ∀ {k}, rl p (σ.symm k) → Ps k = fun g _ s => (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) g s := fun hk => by
    rw [hPs]
    exact if_pos hk
  have pB : ∀ {k}, ¬ rl p (σ.symm k) → Ps k = sideV (nB := nB) (MSrc.lift H k) HM k := fun hk => by
    rw [hPs]
    exact if_neg hk
  have hSC : ∀ k, SideC (fun g s => {c | acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c})
      (fun g => CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g) (bSt (nB := nB) pI.K) (fun i : Fin nB => (stdS pI.K).ub i) pI.K 5
        (eEa pI bd Dm WΦ δc κ Mt K * L.scale Q.1) (Ps k) := by
    intro k
    by_cases hk : rl p (σ.symm k)
    · rw [pR hk]
      refine side_basicU (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hw (hmr k) (hSr k) (hθr k) a3 (fun D => hQr k hk D _) ?_ 5
      have e : 2 * bd.Θ ^ 2 * ((K : ℝ) * L.scale Q.1) = 2 * bd.Θ ^ 2 * K * L.scale Q.1 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hw.le
      unfold eEa
      linarith
    · rw [pB hk]
      refine side_basicB (LO k) (mul_nonneg c0' hw.le) (hoff k).2 ?_ ?_
      · have e : 2 * (MSrc.eOf Dm WΦ δc κ bd Mt * L.scale Q.1 + eSd pI bd * L.scale Q.1) = 2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd) * L.scale Q.1 := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        unfold eEa
        linarith
      · have e : 5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ) * L.scale Q.1) =
            5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) * L.scale Q.1 := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        have c8 : 0 ≤ 2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd) := mul_nonneg zero_le_two (add_nonneg c0' c1)
        unfold eEa
        linarith
  have uen_le : ∀ {B' : ℝ} {F' : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → Fin nB → ℕ →
      LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1)}, B' ≤ eBa pI bd Dm WΦ δc κ Mt K →
      UEn Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K F' B' →
        UEn Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K F' (eBa pI bd Dm WΦ δc κ Mt K) :=
    fun hB h => le_trans h (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB hw.le))
  have hUE : ∀ k, UEn Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K (Ps k) (eBa pI bd Dm WΦ δc κ Mt K) := by
    intro k
    by_cases hk : rl p (σ.symm k)
    · rw [pR hk]
      refine uen_le B3 (uen_roll ?_)
      refine (roll_en (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hw (hmr k) (hSr k) (hθr k) a3 (hQr k hk Sd _)).trans (le_of_eq ?_)
      ring
    · rw [pB hk]
      exact uen_le B2 (uen_basic (LO k) c0' (hoff k).2)
  -- the side functions are the sides on the cells of the uses
  have hAP : ∀ k g, ∀ s ∈ Sd, ∀ c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → ∀ᵐ y ∂(volume : Measure ℝ),
      y ∈ cellInterval L (cel L Q s c) → sdSt pI.K nB (fun j g i s => ph (Ps j g i s)) k g s y =
        MSrc.vSid H HM (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k g s y := by
    intro k g s hsS c hA
    have e0 := sdSt_eq (fun j g i s => ph (Ps j g i s)) k g (i := ⟨stdB pI.K s, hlt s hsS⟩) (s := s) rfl
    rw [e0]
    by_cases hk : rl p (σ.symm k)
    · refine Filter.Eventually.of_forall fun y hy => ?_
      rw [MSrc.vSid_ro H HM ((hro k).2 hk), pR hk]
      exact (rlP_whole hsS hA y ((cel_iff L Q s c y).1 hy)).symm
    · rw [MSrc.vSid_ba H HM fun h => hk ((hro k).1 h), pB hk]
      have e1 : MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k =
          fun g s => ph ((MSrc.lift H k).own g s) := funext fun g => funext fun s => MSrc.vOut_ba H (fun h => hk ((hro k).1 h)) g s
      rw [e1]
      filter_upwards [side_vec (LO k) g (i := ⟨stdB pI.K s, hlt s hsS⟩) hsS rfl] with y hy hyc
      refine hy ?_
      rw [(cel_iff L Q s c y).1 hyc]
      exact hA
  -- the terms with exactly two sides
  have hrg : ∀ r, CellDepthRange (bU (nB := nB) L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K r) N₁ := fun r =>
    dr_mono hs.depths fun I hI => by
      obtain ⟨s, _, c, hA, rfl, hcI, _⟩ := mem_bU.1 hI
      exact hSS (act_cel hSQ hcI (a4 _ s c hA))
  obtain ⟨𝒟p, d1', d2⟩ := HP hs hd p X₁ X₂ 𝒟 hQ hGQ hSS hSQ Gr hbad hHm hDn hOk hBud hτ₂ hnn hMcl v₀ hlf hK hKb hP S1 hlt S3 a1 hrg (L0 0).D2 hQn hNc
    hD1 hD2 hD3 hsep h1 h3 (mul_nonneg A0 hw.le) hBa hSC hUE
    (V' := MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k))
    (P' := MSrc.vSid H HM (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k))
    (MSrc.vOut_ok H) (MSrc.vSid_side H HM) (fun k hk g s => by
      rw [hV k g s]
      exact congrArg ph (if_neg hk)) hAP (fun k hk => MSrc.vSid_whole H HM ((hro k).2 hk)) hE' (fun k g I hI => (hsup k g I hI).1) h72 hc0 hC0 hq hq1 hnc hE
    hMn htp (fun β => by
      rw [nEa_mul]
      have e : (nc : ℝ) * (nc * (nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K) * L.scale Q.1)) =
        nc * (nc * nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K)) * L.scale Q.1 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (kA β) hw.le) (by
      have e : (nc : ℝ) * (nc * (eEa pI bd Dm WΦ δc κ Mt K * L.scale Q.1)) = nc * (nc * eEa pI bd Dm WΦ δc κ Mt K) * L.scale Q.1 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right kB hw.le) (vol_use hM) (Nat.cast_nonneg _) kM b1 b2 b3' b4' b5
  -- the leaf
  have hadm : ∀ g, ∀ I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) g, AdmissibleKernel L I c0 C0 (w I) := by
    intro g I hI
    obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
    exact hs.adm _ (hSS (act_cel hSQ hcI (a4 g s c hA)))
  obtain ⟨St, s1', s2, s3⟩ := ML H HM L0 hF hcr hρ hBβ hNT hM hκ hO (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k))
    (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) (fun k _ => hSr k) (fun k _ => hθr k) hbr hmr (fun k g s c h => a3 g s c h) (Qr := K)
    (fun k hk => hQr k ((hro k).1 hk) Sd _) (fun k hk => hUr k ((hro k).1 hk)) hτ hε thr B1 B3 hBa hm1 (by
      rw [hΘ]
      linarith) (by
      rw [hΘ, hΦ]
      linarith) hmo htE (by linarith) hmA hAA hCp hCpt hCp1 (A₃ := A₃) hDd hθ hθ1 hη hKt hB0 hc0 hC0 hq hq1 hadm (d1'.trans b2') d2 ht he₁ he T hT
  refine ⟨St, s1', s2, le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) s3⟩
  have e : (fun (g : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) I => fourLinearLocalForm (L.scale I.1) (w I)
      fun k => ph (vA Gr N b' lf θ pk k g (dpt Q I))) = fun g I => fourLinearLocalForm (L.scale I.1) (w I)
        fun k => MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k g (dpt Q I) := by
    funext g I
    exact congrArg (fourLinearLocalForm (L.scale I.1) (w I)) (funext fun k => (hV k g (dpt Q I)).symm)
  rw [e]

end

end TrilinearHilbert.Manuscript.Core

/-!
# The invisible uses of one leaf of an attempt

* `emt_use` — the size of a basic input at a use;
* `vA_cell` — the size of the whole outputs at a use;
* `cutV` — the whole outputs at the uses, as sides;
* `eIa` — the constant of their budget;
* **`att_inv`** — at the invisible uses all four whole outputs are sides, and the cell sums have a powered bound only.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg jj)
open Side (Cu Sepd)
open TagGraph (TagT)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok Spl cost3 gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt Grow Gz Gc Czg CrtZ AcZ cB bG wG msk Crt)
open Chart (Atom)
open Sec10 (SegSet wo wT dw wW rl Hs)
open scoped Classical ENNReal NNReal

noncomputable section

/-- The constant of the budgets at the invisible uses per unit length. -/
def eIa (Kb : ℕ) (bd : LBud) (K : ℕ) : ℝ := ((5 * Kb : ℕ) : ℝ) * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) + 2 * bd.Θ ^ 2 * K

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

include hs in
/-- **A basic input at a use** is normalized. -/
theorem emt_use (hQ : cellInterval L Q ⊆ cellInterval L V) (i : Fin 4) {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) (hG : wd s c ++ wo L V Q ∈ G) (d : ℕ) :
    ‖Cu d (cellLeft L Q) (L.scale Q.1) s {c} (emt d (cellLeft L Q) (L.scale Q.1) (f i))‖ ^ 2 ≤ gs (L.scale Q.1) s := by
  have hr := L.scale_pos Q.1
  obtain ⟨c₁, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 hc).1
  have c2 : c₁ < 2 ^ s := by exact_mod_cast (Finset.mem_Ico.1 hc).2
  have x1 := lpt_root (l := cellLeft L Q) hr c2
  have x2 := gi_lpt (l := cellLeft L Q) hr s (c₁ : ℤ)
  have x3 := Sec7.att_cell hs hQ i x1 (s := s) (by
    rw [x2]
    exact hG) (le_refl s) d
  rw [x2] at x3
  exact x3

variable {Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))} {N b' : ℕ} {lf : Leaf} {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
  {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ}

/-- **The whole outputs at a use** are bounded. -/
theorem vA_cell (hQ : cellInterval L Q ⊆ cellInterval L V) (h2 : ∀ i, ∑ a, ‖θ i a‖ ≤ 1) {bd : LBud} (hΘ : bd.Θ = 2)
    (hf : ∀ j a Γ, Fam (cellLeft L Q) (L.scale Q.1) bd.D ((atL Gr N b' lf.col lf j (θ j) (pk j)).bm a Γ) (atL Gr N b' lf.col lf j (θ j) (pk j)).birthΦ
      (atL Gr N b' lf.col lf j (θ j) (pk j)).φΦ (atL Gr N b' lf.col lf j (θ j) (pk j)).αΦ)
    (hk : ∀ j a i, Fam (cellLeft L Q) (L.scale Q.1) bd.D ((atL Gr N b' lf.col lf j (θ j) (pk j)).mkf a i) (atL Gr N b' lf.col lf j (θ j) (pk j)).birthΦ
      (atL Gr N b' lf.col lf j (θ j) (pk j)).φΦ (atL Gr N b' lf.col lf j (θ j) (pk j)).αΦ)
    (ht : ∀ j, ∑ a, ‖(atL Gr N b' lf.col lf j (θ j) (pk j)).θ a‖ ≤ bd.Θ) (k : Fin 4) (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) {s : ℕ} {c : ℤ}
    (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) (hG : wd s c ++ wo L V Q ∈ G) :
    ‖Cu _ (cellLeft L Q) (L.scale Q.1) s {c} (vA Gr N b' lf θ pk k Γ s)‖ ^ 2 ≤ 16 * gs (L.scale Q.1) s := by
  have hr := L.scale_pos Q.1
  have hg := gs_pos hr s
  by_cases hrl : rl p (σ.symm k)
  · have e : vA Gr N b' lf θ pk k Γ s = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) Γ s := if_pos hrl
    rw [e]
    refine (roll_cell (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hr (lcR_bm Gr) (lcR_mk Gr) (lcR_th Gr (h2 k)) Γ s c
      (roU_cell (hs := hs) hQ hrl _ hc hG)).trans ?_
    nlinarith
  · have e : vA Gr N b' lf θ pk k Γ s = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlO (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Γ s := if_neg hrl
    rw [e]
    have kk : ‖Cu (atL Gr N b' lf.col lf k (θ k) (pk k)).d (cellLeft L Q) (L.scale Q.1) s {c} (atL Gr N b' lf.col lf k (θ k) (pk k)).F‖ ^ 2 ≤ gs (L.scale Q.1) s := emt_use (hs := hs) hQ (σ.symm k) hc hG (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
    refine (roll_cell (𝔏 := atL Gr N b' lf.col lf k (θ k) (pk k)) hr (fun a Γ h m => (hf k a Γ).inh h m) (fun a j h m => (hk k a j).inh h m) (ht k) Γ s c (U := fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) (Q := gs (L.scale Q.1) s)
      kk).trans ?_
    rw [hΘ]
    nlinarith

/-- **The whole outputs at the uses**, as sides. -/
def cutV (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' : ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (Sd : Finset ℕ) (Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop) (k : Fin 4) :
    Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℝ → ℂ :=
  if rl p (σ.symm k) then (atR Gr N b' lf.col lf k (θ k) (pk k)).rlP (roU L V Q σ f G M M' L₂ L₃ K p _ k) Sd Ac
  else (atL Gr N b' lf.col lf k (θ k) (pk k)).rlP (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Sd Ac

theorem cutV_side (Sd : Finset ℕ) (Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop) (k : Fin 4) : PSide Sd (cutV Gr N b' lf θ pk Sd Ac k) := by
  unfold cutV
  by_cases h : rl p (σ.symm k)
  · rw [if_pos h]
    exact rlP_side
  · rw [if_neg h]
    exact rlP_side

theorem cutV_whole {Sd : Finset ℕ} {Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop} (k : Fin 4)
    (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (s : ℕ) (c : ℤ) (hsS : s ∈ Sd) (hA : Ac Γ s c) (y : ℝ)
    (hy : gi (cellLeft L Q) (L.scale Q.1) s y = c) : cutV Gr N b' lf θ pk Sd Ac k Γ s y = ph (vA Gr N b' lf θ pk k Γ s) y := by
  by_cases h : rl p (σ.symm k)
  · have e1 : cutV Gr N b' lf θ pk Sd Ac k = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlP (roU L V Q σ f G M M' L₂ L₃ K p _ k) Sd Ac := if_pos h
    have e2 : vA Gr N b' lf θ pk k Γ s = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) Γ s := if_pos h
    rw [e1, e2]
    exact rlP_whole hsS hA y hy
  · have e1 : cutV Gr N b' lf θ pk Sd Ac k = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlP (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Sd Ac := if_neg h
    have e2 : vA Gr N b' lf θ pk k Γ s = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlO (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Γ s := if_neg h
    rw [e1, e2]
    exact rlP_whole hsS hA y hy

variable {i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)}
  {at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1)}
  {ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ}
  {gau : ∀ g, Gau ((atS Gr N b' lf θ pk i₀ at₁ ρ).dg g)}
  {ex : Adr (fun j => ((atS Gr N b' lf θ pk i₀ at₁ ρ).loc j).d) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (atS Gr N b' lf θ pk i₀ at₁ ρ).N → FExp}
  {α₀ : ℝ} {pI : Inp} {nB : ℕ} {Sd : Finset ℕ} {bd : LBud} {Az : ℝ}

/-- **The invisible uses of one leaf.**  `L0` are the conditions of the localized outputs, as for the visible uses. -/
theorem att_inv (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hQ : cellInterval L Q ⊆ cellInterval L V) (hGQ : wo L V Q ∈ G) (hSS : S ⊆ S₀)
    (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P)
    (h2 : ∀ i, ∑ a, ‖θ i a‖ ≤ 1) {hw0 : 0 < L.scale Q.1} (hKb : 1 ≤ pI.K) (S1 : ∀ s ∈ Sd, 4 * pI.K ≤ s)
    (L0 : ∀ j, ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Loc hw0 pI nB Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j bd Az)
    (hΘ : bd.Θ = 2)
    (hsep : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀)
    (hE : 0 < eIa pI.K bd K) {m : ℝ} (hm : 16 ≤ m) {pe : ℝ} (hq : 2 / 3 ≤ pe) {t : ℝ≥0∞} (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒞 : Finset GridCell, ∑ J ∈ 𝒞, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Q.1) / t) ∧
      Spl L 𝒞 (univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false))) pe
        (gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false)) fun g I => fourLinearLocalForm (L.scale I.1) (w I)
          fun k => ph (vA Gr N b' lf θ pk k g (dpt Q I))) 0
        (cost3 pe t (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal m ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eIa pI.K bd K)) (ENNReal.ofReal (eIa pI.K bd K))
          (ENNReal.ofReal (eIa pI.K bd K)) * ENNReal.ofReal (L.scale Q.1)) := by
  have hw := L.scale_pos Q.1
  -- the uses
  have a3 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false g s c → CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c :=
    fun g s c h => Sec7.acz_crt h.2.1
  have a4 : ∀ {g s c}, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false g s c → wd s c ++ wo L V Q ∈ G := fun h =>
    Sec7.att_word hs hQ hSS hSQ h.2.1.2.1
  -- the matched masks are empty
  have hinv : ∀ k g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false g s c → pads (atL Gr N b' lf.col lf k (θ k) (pk k)).bm g
      ((stdS pI.K).ub (stdB pI.K s)) (gi (cellLeft L Q) (L.scale Q.1) ((stdS pI.K).ub (stdB pI.K s)) (lpt (cellLeft L Q) (L.scale Q.1) s c)) = ∅ := by
    intro k g s c hA
    have hv : ¬ vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K g s c := fun h => Bool.false_ne_true (hA.2.2.1 h)
    have k1 := (L0 k).pad g ((stdS pI.K).ub (stdB pI.K s)) (gi (cellLeft L Q) (L.scale Q.1) ((stdS pI.K).ub (stdB pI.K s)) (lpt (cellLeft L Q) (L.scale Q.1) s c))
    refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    obtain ⟨i', hi', _⟩ := mem_map.1 (k1 hi)
    exact hv ⟨k, i', hi'⟩
  have c3 : 0 ≤ 2 * bd.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have c2 : 0 ≤ ((5 * pI.K : ℕ) : ℝ) * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (L0 0).Φ0))
  -- the budgets
  have hbud : ∀ k, ∑ g, ∑ s ∈ Sd, ∫⁻ y, ‖cutV Gr N b' lf θ pk Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) k g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (eIa pI.K bd K * L.scale Q.1) := by
    intro k
    by_cases h : rl p (σ.symm k)
    · have e : cutV Gr N b' lf θ pk Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) k = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlP
          (roU L V Q σ f G M M' L₂ L₃ K p _ k) Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) := if_pos h
      rw [e]
      refine (roll_total (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hw (lcR_mk Gr) (lcR_sepd Gr (h1 k) (hsep k)) (lcR_th Gr ((h2 k).trans (by
        rw [hΘ]
        norm_num : (1 : ℝ) ≤ bd.Θ))) a3 (roU_sum (hs := hs) hQ hGQ h _ Sd _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have e2 : 2 * bd.Θ ^ 2 * ((K : ℝ) * L.scale Q.1) = 2 * bd.Θ ^ 2 * K * L.scale Q.1 := by ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ hw.le
      unfold eIa
      linarith
    · have e : cutV Gr N b' lf θ pk Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) k = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlP
          (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) := if_neg h
      rw [e]
      refine (inv_bud (𝔏 := atL Gr N b' lf.col lf k (θ k) (pk k)) hw hKb (L0 k).D2 (L0 k).sepd (L0 k).msk (L0 k).len (L0 k).th (L0 k).nF S1 a3 (hinv k)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le))
      unfold eIa
      linarith
  -- the kernels
  have hadm : ∀ g, ∀ I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) g, AdmissibleKernel L I c0 C0 (w I) := by
    intro g I hI
    obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
    exact hs.adm _ (hSS (act_cel hSQ hcI hA.2.1.2.1))
  exact inv_spl (V := fun k g s => ph (vA Gr N b' lf θ pk k g s)) (cutV_side Sd _) hE hbud (fun k g s c hsS hA y hy => cutV_whole k g s c hsS hA y hy)
    (fun k g I hI => by
      obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
      show s1 L (ph (vA Gr N b' lf θ pk k g (dpt Q (cel L Q s c)))) (cel L Q s c) ≤ ENNReal.ofReal m
      rw [dpt_cel]
      exact (s1_cu (vA_cell hQ h2 hΘ (fun j => (L0 j).fam) (fun j => (L0 j).msk) (fun j => (L0 j).th) k g hcI (a4 hA))).trans (ENNReal.ofReal_le_ofReal hm))
    hc0 hC0 hq hadm ht

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The mode construction for one leaf of an attempt

* `gd_ex` — an active group forces a main column to exist;
* **`att_data`** — the offsets, the gauges, the expansions of Lemma 8.1 and all conditions `Loc`, for one leaf of an attempt.  The accuracy `κ` of the
  gauges is chosen after the budget `c₀` of the source, and the tolerances `cr, e₀, κ₀` after the budget `C` of the modes.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg jj)
open Side (Cu Sepd)
open TagGraph (TagT)
open TagPath (pathH)
open Sec6 (BCol Ky Vy Vx TreeP ret dL dM nV pM)
open Sec7 (Grow Gz Gc Czg CrtZ AcZ cB bG wG msk Crt Lw)
open Chart (Atom facC)
open Separate (IsRes)
open Sec10 (SegSet wo wT dw wW rl Hs)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- **An active group forces a main column to exist.** -/
theorem gd_ex {N b' c : ℕ} {Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c} {h : ℕ} {m : ℤ} (hN : h ≤ N)
    (hA : AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ h m) : Nonempty (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)) := by
  have h1 : Γ.2.1.1 ∈ (atB hs Q).vl (wd h m) := Sec7.cz_mem (T := atT P Hed Kd hs Q hd) hA.2.2.2
  have h2 := (BCol.mem_vl (B := atB hs Q) (wd h m)).1 h1
  obtain ⟨k, hk, _⟩ := mem_image.1 h2
  obtain ⟨i, _⟩ := Sec7.gn_ex (S := atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) (cat := cat) hN hA.1 (g := Sum.inl k) hk
  exact ⟨i⟩

set_option maxHeartbeats 2000000 in
/-- **The mode construction for one leaf of an attempt.** -/
theorem att_data (c₀ c : ℕ) (hcc : c₀ ≤ c) : ∃ C : ℕ, c ≤ C ∧ ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))} (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) → 0 < P →
    -- the catalogue and the heights of the attempt, as in `att_src`
    (∀ u, ∀ c ∈ cat u, IsRes c.res) → ∀ {ν : ℝ}, (∀ u, ((cat u).length : ℝ) ≤ ν) → 3 * Hs m₀ K ≤ Hed → 1 ≤ Hed →
    Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) ≤ Kd → ∀ {Ht : ℕ} {y : ℝ}, 0 ≤ y → 1 ≤ Ht → 3 * Hs m₀ K ≤ Ht →
    (∀ v : Vy (3 * Hs m₀ K), facC v.1.1 (3 * Hs m₀ K) 2 ≤ Ht) →
    pathH (Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K)))) ((Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) + 2) * dM (Hs m₀ K)) Hed ≤ Ht →
    (Ht : ℝ) ≤ qp c₀ y → ((dM (Hs m₀ K) + dM (Hs m₀ K) : ℕ) : ℝ) ≤ pol c₀ y → max (Real.exp K) 1 ≤ qp c₀ y → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ qp c₀ y →
    -- the leaf
    ∀ {lf : Leaf} {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ},
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) → (∀ i, ∑ a, ‖θ i a‖ ≤ 1) →
    -- the parameters of the modes
    ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ qp c y → ∀ {Mm : ℝ} {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ}, 1 ≤ Mm → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ Mm →
    dM (Hs m₀ K) + dM (Hs m₀ K) ≤ dq → 0 ≤ cr → 0 < e₀ → 0 < κ₀ →
    -- the budgets of the localized outputs, the separation and the depths
    ∀ {N b' Qn Nc : ℕ} {bd : LBud}, (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → 2 ≤ bd.D → cB 5 (Hs m₀ K) + 1 ≤ bd.D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ bd.D → max (Real.exp K) 1 ≤ bd.D → (∀ i, (lf.wd i).length + 1 ≤ bd.m) → bd.Θ = 2 → bd.Φ = 1 →
    ∀ {M₀ : ℝ}, (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    4 * M₀ ≤ bd.NG → ∀ {Sd : Finset ℕ} {nB : ℕ}, (∀ s ∈ Sd, 4 * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ s) → nB * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ N →
    ∀ i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N),
    ∃ (at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1))
      (ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ) (gau : ∀ g, Gau ((atS Gr N b' lf θ pk i₀ at₁ ρ).dg g))
      (ex : Adr (fun j => ((atS Gr N b' lf θ pk i₀ at₁ ρ).loc j).d) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (atS Gr N b' lf θ pk i₀ at₁ ρ).N → FExp)
      (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ) (H : ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Ok (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) (3 * Ht) Df (4 * Hs m₀ K + ⌊ν⌋₊) δc WΦ),
      0 ≤ δc ∧ δc ≤ 1 / κ ∧ |α₀| ≤ 1 ∧ (Df : ℝ) ≤ qp C y ∧ 0 ≤ WΦ ∧ WΦ ≤ qp (c₀ + c₀) y ∧
        (∀ j, ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Loc H.w0 (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) nB Sd
          (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true) j bd (MSrc.azB (4 * Hs m₀ K + ⌊ν⌋₊) WΦ bd)) ∧
        ∀ j, MSrc.OfsOk ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd
          (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true) j κ := by
  obtain ⟨C, hcC, HM⟩ := msrc_ex c₀ c hcc
  refine ⟨C, hcC, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat Gr hQ hGQ hSS hSQ hP hR ν hν hHed hH1 hKd Ht y hy g1 g2 g3 g4
    g5 g6 g7 g8 lf 𝒜 _ θ pk h1 h2 κ hκ1 hκ2 Mm dq I₀ cr e₀ U₀ κ₀ hMm hDMm hdq r0 r1 r2 N b' Qn Nc bd hQn hNc d0 d1' d2 d3 hm1 hΘ hΦ M₀ hsep hNG Sd nB S1 htop i₀
  have hw := L.scale_pos Q.1
  -- the atoms and the offsets
  obtain ⟨at₁, HS⟩ := Sec7.att_src hs hd p X₁ X₂ 𝒟 Gr hP hR hν hHed hH1 hKd hy g1 g2 g3 g4 g5 g6 g7 g8 N b' i₀
  obtain ⟨ρ, ρ1, ρ2⟩ := ofs_src hκ1 (fun j => atL Gr N b' lf.col lf j (θ j) (pk j)) (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd
    (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true) (fun Γ => Γ.2.1.1.1) fun Γ i => Γ.2.1.1.2.θ i
  have hS : (atS Gr N b' lf θ pk i₀ at₁ ρ).Ok c₀ y Ht (4 * Hs m₀ K + ⌊ν⌋₊) := HS lf θ pk (fun j => Sec7.emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm j))) ρ ρ1
  have hdm : ∀ v : Vy (3 * Hs m₀ K), v.1.1 ≤ dM (Hs m₀ K) := fun v => Nat.le_floor (by
    have h1 := v.2.dim
    rwa [Fintype.card_fin] at h1)
  have hdims : ∀ q g, (atS Gr N b' lf θ pk i₀ at₁ ρ).pd q + (atS Gr N b' lf θ pk i₀ at₁ ρ).dg g ≤ dq := fun q g =>
    (Nat.add_le_add (hdm (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N q.2))) (hdm g.2.1)).trans hdq
  obtain ⟨gau, ex, α₀, Df, δc, WΦ, e1, e2, e3, e4, e5, e6, H⟩ := HM (atS Gr N b' lf θ pk i₀ at₁ ρ) y Ht (4 * Hs m₀ K + ⌊ν⌋₊) hS Mm dq hMm hDMm hdims I₀ cr e₀ U₀ κ₀ r0 r1 r2 κ hκ1 hκ2
  refine ⟨at₁, ρ, gau, ex, α₀, Df, δc, WΦ, H, H.δ0, e2, abs_le.2 ⟨le_trans (by norm_num) H.α0.le, e3⟩, e4, e5, e6, fun j => ?_, fun j => ?_⟩
  · -- the conditions of the localized outputs
    refine Sec7.srcG_full Gr lf h1 h2 (fun j => Sec7.emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm j))) i₀ at₁ ρ rfl gau ex α₀ H hQn hNc d0 d1' d2 d3 hm1 hΘ.ge
      (by rw [hΦ]; exact zero_le_one) hP hsep hNG (fun Γ s m hA => ⟨hA.2.1, hA.2.2.2 rfl⟩) (fun Γ s m hA => ?_) S1 htop (fun j => ?_) j ?_
    · obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 hA.2.1.1
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c1
      refine ⟨n, ?_, hn⟩
      rw [hn] at c2
      exact_mod_cast c2
    · rw [hΦ]
      exact Sec7.att_nF hs hQ hGQ (σ.symm j) _
    · rw [hΦ]
      exact Sec7.att_inpB hs hQ hSS hSQ (i := σ.symm j) rfl fun Γ s m hA => hA.2.1.2.1
  · exact ofs_okS (𝔰 := atS Gr N b' lf θ pk i₀ at₁ ρ) (fun Γ => ⟨(e1 Γ).1, (e1 Γ).2.1, (e1 Γ).2.2.2⟩) ρ2 j

end Attempt

end

end TrilinearHilbert.Manuscript.Core

import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3
-- Credit: @joffewilliam

/-!
# Four-Partite Density Cap, Order-Type Core Regularization, and Positive Logarithmic Menelaus Reduction

We decompose `Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3` into four steps:
1. `H1`: Sharp four-partite rainbow line cap `16 * A'.card ≤ S.card ^ 2`, which discharges the
   entire vacuous regime `1 < 16 * ρ` directly in `main`.
2. `H2`: Affine order-type decomposition (`t < 0`, `0 < t < 1`, or `1 < t` on `W0 × W1 × W2`)
   combined with minimum-degree core regularization, extracting an order-uniform dense rainbow core
   at density `ρ / 6` with linear part sizes and linear minimum degrees.
3. `H3`: Strict positivity (`0 < r`), degenerate-triangle collapse (`r = 1`), and six-point
   separation (`w1 ≠ z ∧ w2 ≠ y ∧ w3 ≠ x`) for the affine Menelaus ratio on any order-uniform
   three-partite rainbow family, eliminating the `±1` sign torsion of `ℝˣ`.
4. `H4`: Additive logarithmic Menelaus-ratio concentration (`Real.log r ∈ K` for `K : Finset ℝ`)
   restricted to strictly non-degenerate six-point triangles in an order-uniform regularized core
   under `16 * ρ ≤ 1`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical

/-- Sharp four-partite Turan line cap `16 * A'.card ≤ S.card ^ 2` for rainbow four-point lines. -/
def H1 : Prop :=
  ∀ S W0 W1 W2 W3 : Finset ℝ²,
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ∀ A' : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (W0.filter (fun p => p ∈ L)).card = 1 ∧
        (W1.filter (fun p => p ∈ L)).card = 1 ∧
        (W2.filter (fun p => p ∈ L)).card = 1 ∧
        (W3.filter (fun p => p ∈ L)).card = 1) →
      16 * A'.card ≤ S.card ^ 2

/-- Order-type pigeonhole (`t < 0`, `0 < t < 1`, or `1 < t`) plus minimum-degree core pruning
at density `ρ / 6`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    ∀ S : Finset ℝ², 1 ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ W0 W1 W2 W3 : Finset ℝ²,
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∃ W0' W1' W2' W3' : Finset ℝ²,
          W0' ⊆ W0 ∧ W1' ⊆ W1 ∧ W2' ⊆ W2 ∧ W3' ⊆ W3 ∧
          (ρ / 6) * S.card ≤ W0'.card ∧ (ρ / 6) * S.card ≤ W1'.card ∧
          (ρ / 6) * S.card ≤ W2'.card ∧ (ρ / 6) * S.card ≤ W3'.card ∧
          ∃ A'' ⊆ A', (ρ / 6) * (S.card : ℝ) ^ 2 ≤ A''.card ∧
            (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              (W0'.filter (fun p => p ∈ L)).card = 1 ∧
              (W1'.filter (fun p => p ∈ L)).card = 1 ∧
              (W2'.filter (fun p => p ∈ L)).card = 1 ∧
              (W3'.filter (fun p => p ∈ L)).card = 1) ∧
            (∀ p ∈ W0' ∪ W1' ∪ W2' ∪ W3', (ρ / 6) * S.card ≤ (A''.filter (fun L => p ∈ L)).card) ∧
            ∃ s : Fin 3, ∀ L ∈ A'', ∀ x ∈ W0', ∀ y ∈ W1', ∀ z ∈ W2',
              x ∈ L → y ∈ L → z ∈ L → ∀ t : ℝ, z = (1 - t) • x + t • y →
                (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)

/-- On any order-uniform three-partite rainbow family, the affine Menelaus ratio is strictly
positive, equals `1` on degenerate triangles, and non-degenerate triangles have six distinct
points. -/
def H3 : Prop :=
  ∀ (s : Fin 3) (S W0 W1 W2 : Finset ℝ²),
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W1 W2 →
    ∀ L1 L2 L3 : AffineSubspace ℝ ℝ²,
      L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      L3 ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (W0.filter (fun p => p ∈ L1)).card = 1 →
      (W1.filter (fun p => p ∈ L1)).card = 1 →
      (W2.filter (fun p => p ∈ L1)).card = 1 →
      (W0.filter (fun p => p ∈ L2)).card = 1 →
      (W1.filter (fun p => p ∈ L2)).card = 1 →
      (W2.filter (fun p => p ∈ L2)).card = 1 →
      (W0.filter (fun p => p ∈ L3)).card = 1 →
      (W1.filter (fun p => p ∈ L3)).card = 1 →
      (W2.filter (fun p => p ∈ L3)).card = 1 →
      ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
        x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
        x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
        w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
        ∀ t1 t2 t3 : ℝ,
          w1 = (1 - t1) • x + t1 • y →
          z = (1 - t2) • x + t2 • w2 →
          z = (1 - t3) • w3 + t3 • y →
          ((s = 0 ∧ t1 < 0) ∨ (s = 1 ∧ 0 < t1 ∧ t1 < 1) ∨ (s = 2 ∧ 1 < t1)) →
          ((s = 0 ∧ t2 < 0) ∨ (s = 1 ∧ 0 < t2 ∧ t2 < 1) ∨ (s = 2 ∧ 1 < t2)) →
          ((s = 0 ∧ t3 < 0) ∨ (s = 1 ∧ 0 < t3 ∧ t3 < 1) ∨ (s = 2 ∧ 1 < t3)) →
          0 < (1 - t2) * (t1 / (1 - t1)) / t3 ∧
          ((L1 = L2 ∨ L1 = L3 ∨ L2 = L3) → (1 - t2) * (t1 / (1 - t1)) / t3 = 1) ∧
          ((L1 ≠ L2 ∧ L1 ≠ L3 ∧ L2 ≠ L3) → w1 ≠ z ∧ w2 ≠ y ∧ w3 ≠ x)

/-- Additive logarithmic Menelaus-ratio concentration on strictly non-degenerate six-point triangles
in an order-uniform regularized four-partite rainbow core under `16 * ρ ≤ 1`. -/
def H4 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → 16 * ρ ≤ 1 → ∀ s : Fin 3, ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ W0 W1 W2 W3 : Finset ℝ²,
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ρ * S.card ≤ W0.card → ρ * S.card ≤ W1.card →
      ρ * S.card ≤ W2.card → ρ * S.card ≤ W3.card →
      ∀ A'' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A''.card →
        (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, ρ * S.card ≤ (A''.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ A'', ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, x ∈ L → y ∈ L → z ∈ L →
          ∀ t : ℝ, z = (1 - t) • x + t • y →
            (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)) →
        ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              L1 ≠ L2 → L1 ≠ L3 → L2 ≠ L3 →
              ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
                w1 ≠ z → w2 ≠ y → w3 ≠ x →
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  Real.log ((1 - t2) * (t1 / (1 - t1)) / t3) ∈ K

lemma mem_sub_of_filter_card_one {W V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hWV : W ⊆ V) (hW : (W.filter (fun p => p ∈ L)).card = 1)
    (hV : (V.filter (fun p => p ∈ L)).card = 1) {p : ℝ²} (hpV : p ∈ V) (hpL : p ∈ L) :
    p ∈ W := by
  have hsub : W.filter (fun q => q ∈ L) ⊆ V.filter (fun q => q ∈ L) :=
    Finset.filter_subset_filter _ hWV
  have heq : W.filter (fun q => q ∈ L) = V.filter (fun q => q ∈ L) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hpW : p ∈ W.filter (fun q => q ∈ L) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨hpV, hpL⟩
  exact (Finset.mem_filter.mp hpW).1

lemma lift_log_set {s : Fin 3} {S W0 W1 W2 W3 W0' W1' W2' W3' : Finset ℝ²}
    {A' A'' B : Finset (AffineSubspace ℝ ℝ²)} {K : Finset ℝ} {k : ℕ}
    (h3 : H3)
    (hW0'S : W0' ⊆ S) (hW1'S : W1' ⊆ S) (hW2'S : W2' ⊆ S)
    (hW0' : W0' ⊆ W0) (hW1' : W1' ⊆ W1) (hW2' : W2' ⊆ W2)
    (hd01 : Disjoint W0' W1') (hd02 : Disjoint W0' W2') (hd12 : Disjoint W1' W2')
    (hA''A' : A'' ⊆ A') (hBA'' : B ⊆ A'')
    (hArb : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1)
    (hA''rb : ∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0'.filter (fun p => p ∈ L)).card = 1 ∧
      (W1'.filter (fun p => p ∈ L)).card = 1 ∧
      (W2'.filter (fun p => p ∈ L)).card = 1 ∧
      (W3'.filter (fun p => p ∈ L)).card = 1)
    (hord : ∀ L ∈ A'', ∀ x ∈ W0', ∀ y ∈ W1', ∀ z ∈ W2',
      x ∈ L → y ∈ L → z ∈ L → ∀ t : ℝ, z = (1 - t) • x + t • y →
        (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t))
    (hKcard : K.card ≤ k)
    (hK : ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
      L1 ≠ L2 → L1 ≠ L3 → L2 ≠ L3 →
      ∀ x ∈ W0', ∀ y ∈ W1', ∀ z ∈ W2', ∀ w1 ∈ W2', ∀ w2 ∈ W1', ∀ w3 ∈ W0',
        w1 ≠ z → w2 ≠ y → w3 ≠ x →
        x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
        x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
        w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
        ∀ t1 t2 t3 : ℝ,
          w1 = (1 - t1) • x + t1 • y →
          z = (1 - t2) • x + t2 • w2 →
          z = (1 - t3) • w3 + t3 • y →
          Real.log ((1 - t2) * (t1 / (1 - t1)) / t3) ∈ K) :
    ∃ Ku : Finset ℝˣ, Ku.card ≤ k + 1 ∧
      ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
        ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
          x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
          x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
          w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
          ∀ t1 t2 t3 : ℝ,
            w1 = (1 - t1) • x + t1 • y →
            z = (1 - t2) • x + t2 • w2 →
            z = (1 - t3) • w3 + t3 • y →
            ∃ u ∈ Ku, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3 := by
  let expU : ℝ → ℝˣ := fun c => Units.mk0 (Real.exp c) (Real.exp_pos c).ne'
  let Ku : Finset ℝˣ := insert 1 (K.image expU)
  refine ⟨Ku, ?_, ?_⟩
  · calc
      Ku.card ≤ (K.image expU).card + 1 := Finset.card_insert_le _ _
      _ ≤ K.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ k + 1 := Nat.add_le_add_right hKcard 1
  · intro L1 hL1 L2 hL2 L3 hL3 x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
      hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
    have hL1'' := hBA'' hL1
    have hL2'' := hBA'' hL2
    have hL3'' := hBA'' hL3
    have h1'' := hA''rb L1 hL1''
    have h2'' := hA''rb L2 hL2''
    have h3'' := hA''rb L3 hL3''
    have h1' := hArb L1 (hA''A' hL1'')
    have h2' := hArb L2 (hA''A' hL2'')
    have h3' := hArb L3 (hA''A' hL3'')
    have hx' : x ∈ W0' := mem_sub_of_filter_card_one hW0' h1''.2.1 h1'.2.1 hx hx1
    have hy' : y ∈ W1' := mem_sub_of_filter_card_one hW1' h1''.2.2.1 h1'.2.2.1 hy hy1
    have hw1' : w1 ∈ W2' := mem_sub_of_filter_card_one hW2' h1''.2.2.2.1 h1'.2.2.2.1 hw1 hw11
    have hw2' : w2 ∈ W1' := mem_sub_of_filter_card_one hW1' h2''.2.2.1 h2'.2.2.1 hw2 hw22
    have hz' : z ∈ W2' := mem_sub_of_filter_card_one hW2' h2''.2.2.2.1 h2'.2.2.2.1 hz hz2
    have hw3' : w3 ∈ W0' := mem_sub_of_filter_card_one hW0' h3''.2.1 h3'.2.1 hw3 hw33
    have ho1 := hord L1 hL1'' x hx' y hy' w1 hw1' hx1 hy1 hw11 t1 ht1
    have ho2 := hord L2 hL2'' x hx' w2 hw2' z hz' hx2 hw22 hz2 t2 ht2
    have ho3 := hord L3 hL3'' w3 hw3' y hy' z hz' hw33 hy3 hz3 t3 ht3
    obtain ⟨hpos, hdeg, hsep⟩ := h3 s S W0' W1' W2' hW0'S hW1'S hW2'S hd01 hd02 hd12
      L1 L2 L3 h1''.1 h2''.1 h3''.1
      h1''.2.1 h1''.2.2.1 h1''.2.2.2.1
      h2''.2.1 h2''.2.2.1 h2''.2.2.2.1
      h3''.2.1 h3''.2.2.1 h3''.2.2.2.1
      x hx' y hy' z hz' w1 hw1' w2 hw2' w3 hw3'
      hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3 ho1 ho2 ho3
    by_cases hd : L1 = L2 ∨ L1 = L3 ∨ L2 = L3
    · refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
      simp [hdeg hd]
    · have hnd : L1 ≠ L2 ∧ L1 ≠ L3 ∧ L2 ≠ L3 :=
        ⟨fun h => hd (Or.inl h), fun h => hd (Or.inr (Or.inl h)), fun h => hd (Or.inr (Or.inr h))⟩
      obtain ⟨hw1z, hw2y, hw3x⟩ := hsep hnd
      have hlog : Real.log ((1 - t2) * (t1 / (1 - t1)) / t3) ∈ K :=
        hK L1 hL1 L2 hL2 L3 hL3 hnd.1 hnd.2.1 hnd.2.2
          x hx' y hy' z hz' w1 hw1' w2 hw2' w3 hw3' hw1z hw2y hw3x
          hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
      refine ⟨expU (Real.log ((1 - t2) * (t1 / (1 - t1)) / t3)),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem expU hlog), ?_⟩
      simp [expU, Real.exp_log hpos]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 ρ hρ
  by_cases hρ16 : 16 * ρ ≤ 1
  · have hρ6 : 0 < ρ / 6 := by linarith
    have hρ6_16 : 16 * (ρ / 6) ≤ 1 := by linarith
    obtain ⟨k0, η0, hη0, N0, hN0⟩ := h4 (ρ / 6) hρ6 hρ6_16 0
    obtain ⟨k1, η1, hη1, N1, hN1⟩ := h4 (ρ / 6) hρ6 hρ6_16 1
    obtain ⟨k2, η2, hη2, N2, hN2⟩ := h4 (ρ / 6) hρ6 hρ6_16 2
    let kmax : ℕ := max k0 (max k1 k2)
    let η : ℝ := min η0 (min η1 η2)
    have hη : 0 < η := lt_min hη0 (lt_min hη1 hη2)
    refine ⟨kmax + 1, η, hη, max 1 (max N0 (max N1 N2)), ?_⟩
    intro S hS hcap W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
      _ _ _ _ A' hAdense hArb _ _ _ _
    have hS1 : 1 ≤ S.card := (le_max_left 1 _).trans hS
    obtain ⟨W0', W1', W2', W3', hW0'W, hW1'W, hW2'W, hW3'W, hW0'c, hW1'c, hW2'c, hW3'c,
      A'', hA''A', hA''dense, hA''rb, hA''deg, s, hord⟩ :=
      h2 ρ hρ S hS1 hcap W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 A' hAdense hArb
    have hW0'S : W0' ⊆ S := hW0'W.trans hW0
    have hW1'S : W1' ⊆ S := hW1'W.trans hW1
    have hW2'S : W2' ⊆ S := hW2'W.trans hW2
    have hW3'S : W3' ⊆ S := hW3'W.trans hW3
    have hd01 : Disjoint W0' W1' := h01.mono hW0'W hW1'W
    have hd02 : Disjoint W0' W2' := h02.mono hW0'W hW2'W
    have hd03 : Disjoint W0' W3' := h03.mono hW0'W hW3'W
    have hd12 : Disjoint W1' W2' := h12.mono hW1'W hW2'W
    have hd13 : Disjoint W1' W3' := h13.mono hW1'W hW3'W
    have hd23 : Disjoint W2' W3' := h23.mono hW2'W hW3'W
    have hS2nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    fin_cases s
    · obtain ⟨B, hBA'', hBcard, K, hKcard, hK⟩ :=
        hN0 S ((le_max_left N0 _).trans ((le_max_right 1 _).trans hS)) hcap
          W0' W1' W2' W3' hW0'S hW1'S hW2'S hW3'S hd01 hd02 hd03 hd12 hd13 hd23
          hW0'c hW1'c hW2'c hW3'c A'' hA''dense hA''rb hA''deg hord
      obtain ⟨Ku, hKucard, hKu⟩ :=
        lift_log_set h3 hW0'S hW1'S hW2'S hW0'W hW1'W hW2'W hd01 hd02 hd12
          hA''A' hBA'' hArb hA''rb hord (hKcard.trans (le_max_left _ _)) hK
      refine ⟨B, hBA''.trans hA''A', ?_, Ku, hKucard, hKu⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS2nn).trans hBcard
    · obtain ⟨B, hBA'', hBcard, K, hKcard, hK⟩ :=
        hN1 S ((le_max_left N1 _).trans ((le_max_right N0 _).trans ((le_max_right 1 _).trans hS)))
          hcap W0' W1' W2' W3' hW0'S hW1'S hW2'S hW3'S hd01 hd02 hd03 hd12 hd13 hd23
          hW0'c hW1'c hW2'c hW3'c A'' hA''dense hA''rb hA''deg hord
      obtain ⟨Ku, hKucard, hKu⟩ :=
        lift_log_set h3 hW0'S hW1'S hW2'S hW0'W hW1'W hW2'W hd01 hd02 hd12
          hA''A' hBA'' hArb hA''rb hord
          (hKcard.trans ((le_max_left _ _).trans (le_max_right _ _))) hK
      refine ⟨B, hBA''.trans hA''A', ?_, Ku, hKucard, hKu⟩
      exact (mul_le_mul_of_nonneg_right ((min_le_right η0 (min η1 η2)).trans (min_le_left η1 η2)) hS2nn).trans hBcard
    · obtain ⟨B, hBA'', hBcard, K, hKcard, hK⟩ :=
        hN2 S ((le_max_right N1 _).trans ((le_max_right N0 _).trans ((le_max_right 1 _).trans hS)))
          hcap W0' W1' W2' W3' hW0'S hW1'S hW2'S hW3'S hd01 hd02 hd03 hd12 hd13 hd23
          hW0'c hW1'c hW2'c hW3'c A'' hA''dense hA''rb hA''deg hord
      obtain ⟨Ku, hKucard, hKu⟩ :=
        lift_log_set h3 hW0'S hW1'S hW2'S hW0'W hW1'W hW2'W hd01 hd02 hd12
          hA''A' hBA'' hArb hA''rb hord
          (hKcard.trans ((le_max_right _ _).trans (le_max_right _ _))) hK
      refine ⟨B, hBA''.trans hA''A', ?_, Ku, hKucard, hKu⟩
      exact (mul_le_mul_of_nonneg_right ((min_le_right η0 (min η1 η2)).trans (min_le_right η1 η2)) hS2nn).trans hBcard
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S hS _ W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
      _ _ _ _ A' hAdense hArb _ _ _ _
    exfalso
    have hcap16 : 16 * A'.card ≤ S.card ^ 2 :=
      h1 S W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 A' hArb
    have hcapR : (16 : ℝ) * (A'.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      exact_mod_cast hcap16
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by nlinarith
    have hgt : 1 < 16 * ρ := lt_of_not_ge hρ16
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1

section

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1.H1
-- Credit: @dogaozden
-- Two marked points from disjoint classes determine a rainbow line, so the line count is at most
-- each product of two class sizes; AM-GM over the four classes gives 16 * A' <= |S|^2.

open EuclideanGeometry
open scoped Classical

theorem oc16_line_rep {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := h
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

theorem oc16_pt {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (fun p => p ∈ L)).card = 1) : ∃ x, x ∈ W ∧ x ∈ L := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hmem : x ∈ W.filter (fun p => p ∈ L) := by rw [hx]; exact Finset.mem_singleton_self x
  exact ⟨x, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩

theorem oc16_pair {S Wa Wb : Finset ℝ²} (hd : Disjoint Wa Wb)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (Wa.filter (fun p => p ∈ L)).card = 1 ∧ (Wb.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ Wa.card * Wb.card := by
  have ha : ∀ L ∈ A, ∃ x, x ∈ Wa ∧ x ∈ L := fun L hL => oc16_pt (hA L hL).2.1
  have hb : ∀ L ∈ A, ∃ x, x ∈ Wb ∧ x ∈ L := fun L hL => oc16_pt (hA L hL).2.2
  choose! fa hfa using ha
  choose! fb hfb using hb
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun L => (fa L, fb L))
  · intro L hL
    exact Finset.mem_product.mpr ⟨(hfa L hL).1, (hfb L hL).1⟩
  · intro L hL L' hL' he
    have hL0 : L ∈ A := hL
    have hL0' : L' ∈ A := hL'
    simp only [Prod.mk.injEq] at he
    have hne : fa L ≠ fb L := by
      intro h
      exact Finset.disjoint_left.mp hd (hfa L hL0).1 (h ▸ (hfb L hL0).1)
    have e1 := oc16_line_rep (hA L hL0).1 (hfa L hL0).2 (hfb L hL0).2 hne
    have e2 := oc16_line_rep (hA L' hL0').1 (hfa L' hL0').2 (hfb L' hL0').2 (he.1 ▸ he.2 ▸ hne)
    rw [← e1, ← e2, he.1, he.2]

theorem oc16_arith (A a b c d s : ℕ) (hab : A ≤ a * b) (hcd : A ≤ c * d)
    (hs : a + b + c + d ≤ s) : 16 * A ≤ s ^ 2 := by
  have h1 : A * A ≤ (a * b) * (c * d) := Nat.mul_le_mul hab hcd
  have h2 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have : (4 * (a * b) : ℤ) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast this
  have h2' : 4 * (c * d) ≤ (c + d) * (c + d) := by
    have : (4 * (c * d) : ℤ) ≤ (c + d) * (c + d) := by nlinarith [sq_nonneg ((c : ℤ) - d)]
    exact_mod_cast this
  have h3 : (4 * A) * (4 * A) ≤ ((a + b) * (c + d)) * ((a + b) * (c + d)) := by
    nlinarith [Nat.mul_le_mul h2 h2']
  have h4 : 4 * A ≤ (a + b) * (c + d) := Nat.mul_self_le_mul_self_iff.mp h3
  have h5 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) * (a + b + c + d) := by
    have : (4 * ((a + b) * (c + d)) : ℤ) ≤ (a + b + c + d) * (a + b + c + d) := by
      nlinarith [sq_nonneg ((a : ℤ) + b - c - d)]
    exact_mod_cast this
  have h6 : (a + b + c + d) * (a + b + c + d) ≤ s * s := Nat.mul_le_mul hs hs
  rw [sq]
  nlinarith

theorem candC_solution_0 : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H1 := by
  intro S W0 W1 W2 W3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 A' hA
  have p01 := oc16_pair d01 A' (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.1⟩)
  have p23 := oc16_pair d23 A' (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1, (hA L hL).2.2.2.2⟩)
  have hu : (W0 ∪ W1 ∪ W2 ∪ W3).card = W0.card + W1.card + W2.card + W3.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · exact d01
    · exact Finset.disjoint_union_left.mpr ⟨d02, d12⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hle := Finset.card_le_card hsub
  rw [hu] at hle
  exact oc16_arith A'.card W0.card W1.card W2.card W3.card S.card p01 p23 hle

end

import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3
-- Credit: @dogaozden

namespace Scratch101R2H1R3H2R2H2R3H3

open EuclideanGeometry Finset
open scoped Classical

theorem main :
    (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
    (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ),
        MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
        ∀ R : Finset ℝ,
          (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
    ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ T₁,
    (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
    (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
    (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
    (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
    d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
    ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
    (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K := by
  intro _ _ η₀ hη₀
  refine ⟨1, η₀ / 54, by positivity, 0, ?_⟩
  intro S _ _ T₁ hED hT₁ _ _ _ _ a b d habd
  refine ⟨T₁, Finset.Subset.refl T₁, hT₁, {1}, by simp, ?_⟩
  intro x y z h1 h2 h3
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  obtain ⟨w3, hw3⟩ := h3
  have e1 : (x, y, w1) ∈ T₁ := hw1
  have e2 : (x, w2, z) ∈ T₁ := hw2
  have e3 : (w3, y, z) ∈ T₁ := hw3
  obtain ⟨_, _, _, hbar1⟩ := habd (x, y, w1) e1
  obtain ⟨_, _, _, hbar2⟩ := habd (x, w2, z) e2
  obtain ⟨_, _, _, hbar3⟩ := habd (w3, y, z) e3
  have hd1 : d x y = b y w1 / a x w1 := hbar1
  have hd2 : d x z = b w2 z / a x z := hbar2
  have hd3 : d w3 y = b y z / a w3 z := hbar3
  have hxz : x = w3 := hED.inj₀ e3 e2
  subst hxz
  have hyz : y = w2 := hED.inj₁ e3 e2
  subst hyz
  have hzw : z = w1 := hED.inj₂ e3 e1
  subst hzw
  simp only [hd1, hd2, hd3]
  rw [div_div_div_eq]
  simp

end Scratch101R2H1R3H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H3 :=
  Scratch101R2H1R3H2R2H2R3H3.main

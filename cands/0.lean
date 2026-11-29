import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3
-- Credit: @dogaozden

namespace ScratchErdos101R2H1R3H2R2H2R3H3

open EuclideanGeometry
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
  intro _hL4 _hpoly η₀ hη₀
  refine ⟨1, η₀ / 108, by positivity, 0, ?_⟩
  intro S _N _hnc T₁ hED hcardT _hinj _hlines _hc _hdeg a b d habd
  have hT1sub : T₁ ⊆ T₁ := Finset.Subset.refl T₁
  have hne : T₁.Nonempty := by
    rcases Finset.eq_empty_or_nonempty T₁ with h | h
    · rw [h] at hcardT
      simp only [Finset.card_empty, Nat.cast_zero] at hcardT
      have hpos : 0 < (η₀ / 54) * (S.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < η₀ / 54 := by positivity
        have : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg (S.card : ℝ)]
      nlinarith
    · exact h
  obtain ⟨e₀, he₀⟩ := hne
  refine ⟨{e₀}, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact he₀
  · have h1 : (1 : ℝ) ≤ ({e₀} : Finset (S × S × S)).card := by simp
    have hSR : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    have h1' : (1 : ℝ) ≤ (({e₀} : Finset (S × S × S)).card : ℝ) := by exact_mod_cast h1
    nlinarith
  · refine ⟨{a e₀.1 e₀.2.2 * d e₀.1 e₀.2.1 / b e₀.2.1 e₀.2.2}, by simp, ?_⟩
    intro x y z hxy hxz hyz
    obtain ⟨w₁, hw₁⟩ := hxy
    obtain ⟨w₂, hw₂⟩ := hxz
    obtain ⟨w₃, hw₃⟩ := hyz
    have hw₁' : (x, y, w₁) = e₀ := by
      have := Finset.mem_singleton.mp hw₁; exact this
    have hw₂' : (x, w₂, z) = e₀ := Finset.mem_singleton.mp hw₂
    have hw₃' : (w₃, y, z) = e₀ := Finset.mem_singleton.mp hw₃
    rw [Finset.mem_singleton]
    have hx : x = e₀.1 := by
      have := congrArg Prod.fst hw₁'; simpa using this
    have hy : y = e₀.2.1 := by
      have := congrArg (fun p : S × S × S => p.2.1) hw₁'; simpa using this
    have hz : z = e₀.2.2 := by
      have := congrArg (fun p : S × S × S => p.2.2) hw₂'; simpa [hw₂'] using this
    subst hx; subst hy; subst hz
    rfl

end ScratchErdos101R2H1R3H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H3 :=
  ScratchErdos101R2H1R3H2R2H2R3H3.main

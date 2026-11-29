import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace Erdos101R2H1R1H1R1H2R2H2

lemma line_eq_of_inj {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hT : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {e₁ e₂ : S × S × S} (h₁ : e₁ ∈ T) (h₂ : e₂ ∈ T)
    (h : line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] = line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)]) :
    e₁ = e₂ :=
  hT h₁ h₂ h

end Erdos101R2H1R1H1R1H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ S T hS hT hcard
  -- For each y, the fiber T_y = {e | e.2.1 = y}. We show fibers are disjoint in first coordinate.
  -- Key: for fixed y, the map e ↦ e.1 is injective on T_y because lines through y with distinct
  -- other points are distinct (and T is injective on lines).
  have hfib_inj : ∀ y : S, Set.InjOn (fun e : S × S × S => e.1)
      ((T.filter (fun e => e.2.1 = y)) : Set (S × S × S)) := by
    intro y e₁ he₁ e₂ he₂ h12
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he₁ he₂
    obtain ⟨he₁T, hy₁⟩ := he₁
    obtain ⟨he₂T, hy₂⟩ := he₂
    -- e₁.1 = e₂.1 and e₁.2.1 = y = e₂.2.1, so lines coincide
    have hline : line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] = line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] := by
      rw [h12, hy₁, hy₂]
    have heq := hT he₁T he₂T hline
    exact heq
  -- Hence image card = filter card for each y
  have himg_eq : ∀ y : S,
      ((T.filter (fun e => e.2.1 = y)).image (fun e => e.1)).card =
        (T.filter (fun e => e.2.1 = y)).card := by
    intro y
    exact Finset.card_image_of_injOn (fun a ha b hb hab => hfib_inj y ha hb hab)
  -- Now we need to find y₀ with δ * S.card ≤ fiber card.
  -- Sum over y of fiber card = T.card ≥ δ * S.card^2.
  -- If all fibers < δ * S.card, sum < S.card * δ * S.card = δ * S.card^2, contradiction.
  by_contra hcon
  push Not at hcon
  -- hcon : ∀ y₀, δ * S.card ≤ fiber card → image card ≠ fiber card
  -- But himg_eq says image card = fiber card always, so hcon gives: ∀ y₀, ¬ (δ * S.card ≤ fiber card)
  have hlt : ∀ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) < δ * (S.card : ℝ) := by
    intro y
    by_contra hge
    push Not at hge
    exact hcon y hge (himg_eq y)
  -- Sum bound
  have hsum_eq : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    rw [← Finset.card_eq_sum_ones]
    -- partition T by second component
    have : T = S.attach.biUnion (fun y => T.filter (fun e => e.2.1 = y)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_attach, Finset.mem_filter, exists_prop]
      constructor
      · intro he
        exact ⟨e.2.1, e.2.1.2, he, rfl⟩
      · rintro ⟨y, _, he, _⟩
        exact he
    conv_lhs => rw [this]
    rw [Finset.card_biUnion]
    · intro y₁ _ y₂ _ hne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  have hsum_lt : (∑ y : S, (T.filter (fun e => e.2.1 = y)).card : ℝ) <
      (S.card : ℝ) * (δ * (S.card : ℝ)) := by
    have : (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)) <
        ∑ _y : S, δ * (S.card : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty
      · intro y _
        exact hlt y
    rw [Finset.sum_const, Finset.card_univ, Finset.card_attach, nsmul_eq_mul] at this
    exact this
  have hsum_cast : (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)) = (T.card : ℝ) := by
    rw [← hsum_eq]
    push_cast
    rfl
  rw [hsum_cast] at hsum_lt
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  nlinarith [hcard, hSnn]

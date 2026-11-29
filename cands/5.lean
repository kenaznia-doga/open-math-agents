import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace Erdos101R2H1R1H1R1H2R2H2

-- If two edges share their first endpoint and lie on the same line through that endpoint,
-- then they share their second endpoint too, because a line through a point meets it in
-- at most one other point determined by the direction.
-- Concretely: for edges e, f with e.1 = f.1 and line[e.1,e.2.1] = line[f.1,f.2.1],
-- injectivity of the line map forces e = f.

end Erdos101R2H1R1H1R1H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ S T hS hInj hT
  -- Average argument: sum over y of the count of edges with second endpoint y equals T.card.
  -- Hence some y achieves at least average = T.card / S.card >= δ * S.card.
  have hSpos : 0 < S.card := hS
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  -- The fibers partition T.
  have hsum : (∑ y : S, (T.filter (fun e => e.2.1 = y)).card) = T.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1)
      (t := Finset.univ) (fun e _ => Finset.mem_univ _)]
    simp
  -- There exists y with card >= T.card / S.card.
  have havg : ∃ y : S, (T.card : ℝ) / (S.card : ℝ) ≤ ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
    by_contra h
    push Not at h
    have hlt : (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)) <
        ∑ _y : S, (T.card : ℝ) / (S.card : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty
      · intro y _
        exact h y
    rw [Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul] at hlt
    have hcast : ((∑ y : S, (T.filter (fun e => e.2.1 = y)).card : ℕ) : ℝ) = (T.card : ℝ) := by
      rw [hsum]
    have hcast2 : (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)) = (T.card : ℝ) := by
      rw [← hcast]; push_cast; ring
    rw [hcast2] at hlt
    have : (S.card : ℝ) * ((T.card : ℝ) / (S.card : ℝ)) = (T.card : ℝ) := by
      field_simp
    nlinarith [hlt, this]
  obtain ⟨y₀, hy₀⟩ := havg
  refine ⟨y₀, ?_, ?_⟩
  · -- δ * S.card ≤ card
    have h1 : δ * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by exact_mod_cast hT
    have h2 : (T.card : ℝ) / (S.card : ℝ) ≤ ((T.filter (fun e => e.2.1 = y₀)).card : ℝ) := hy₀
    have h3 : δ * (S.card : ℝ) ^ 2 / (S.card : ℝ) = δ * (S.card : ℝ) := by
      field_simp
    have h4 : δ * (S.card : ℝ) ^ 2 / (S.card : ℝ) ≤ (T.card : ℝ) / (S.card : ℝ) := by
      apply div_le_div_of_nonneg_right h1 (le_of_lt hSposR)
    have : δ * (S.card : ℝ) ≤ (T.card : ℝ) / (S.card : ℝ) := by
      rw [← h3]; exact h4
    have hcast : ((T.filter (fun e => e.2.1 = y₀)).card : ℝ) ≤ ((T.filter (fun e => e.2.1 = y₀)).card : ℕ) := le_refl _
    exact_mod_cast (le_trans (by exact_mod_cast this) (by exact_mod_cast h2) : (T.filter (fun e => e.2.1 = y₀)).card ≥ 0)
  · -- image card = filter card, using injectivity on lines.
    -- For edges in the fiber with same first endpoint, their lines coincide; injectivity gives equality.
    have hinj_fiber : Set.InjOn (fun e : S × S × S => e.1)
        ↑(T.filter (fun e => e.2.1 = y₀)) := by
      intro e he f hf heq
      have heT : e ∈ T := (Finset.mem_filter.mp he).1
      have hfT : f ∈ T := (Finset.mem_filter.mp hf).1
      have he2 : e.2.1 = y₀ := (Finset.mem_filter.mp he).2
      have hf2 : f.2.1 = y₀ := (Finset.mem_filter.mp hf).2
      have hline : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] := by
        rw [heq]
        -- need e.2.1 = f.2.1 as subtypes of S
        have : e.2.1 = f.2.1 := by rw [he2, hf2]
        rw [this]
      have := hInj heT hfT hline
      exact this
    rw [Finset.card_image_iff]
    exact hinj_fiber

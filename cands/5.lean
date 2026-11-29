import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace Erdos101R2H1R1H1R1H2R2H2

lemma line_eq_of_inj {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hT : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {e f : S × S × S} (he : e ∈ T) (hf : f ∈ T) (h1 : e.1 = f.1) (h2 : e.2.1 = f.2.1) :
    e = f := by
  apply hT he hf
  rw [h1, h2]

end Erdos101R2H1R1H1R1H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ S T hS hT hTcard
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (show 0 < S.card by omega)
  -- average over y : S of the count of triples with second coordinate y
  have hsum : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    rw [← Finset.card_eq_sum_ones]
    rw [Finset.card_eq_sum_ones]
    rw [Finset.sum_fiberwise]
    rfl
  -- there exists y with count ≥ δ * |S|
  have hex : ∃ y₀ : S, δ * (S.card : ℝ) ≤ (T.filter (fun e => e.2.1 = y₀)).card := by
    by_contra h
    push Not at h
    have hlt : (T.card : ℝ) < ∑ _y : S, δ * (S.card : ℝ) := by
      rw [← hsum]
      rw [Nat.cast_sum]
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty
      · intro y _
        exact h y
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hlt
    have : (∑ _y : S, δ * (S.card : ℝ)) = (S.card : ℝ) * (δ * (S.card : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [this] at hlt
    nlinarith [hTcard, hSpos, hδ]
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, ?_⟩
  -- the map e ↦ e.1 is injective on the fiber
  let F := T.filter (fun e => e.2.1 = y₀)
  have hinj : Set.InjOn (fun e : S × S × S => e.1) (F : Set (S × S × S)) := by
    intro e he f hf heq
    have heT : e ∈ T := (Finset.mem_filter.mp he).1
    have hfT : f ∈ T := (Finset.mem_filter.mp hf).1
    have he2 : e.2.1 = y₀ := (Finset.mem_filter.mp he).2
    have hf2 : f.2.1 = y₀ := (Finset.mem_filter.mp hf).2
    exact Erdos101R2H1R1H1R1H2R2H2.line_eq_of_inj hT heT hfT heq (by rw [he2, hf2])
  rw [Finset.card_image_of_injOn hinj]

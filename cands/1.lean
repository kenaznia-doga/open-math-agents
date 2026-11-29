import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
import Mathlib

namespace E101H2R2H2

open EuclideanGeometry
open scoped Classical

end E101H2R2H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ S T hS hTinj hTcard
  -- Choose y₀ maximizing the number of edges whose second point is y₀.
  have hne : T.Nonempty := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · exfalso
      rw [h] at hTcard
      have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
      nlinarith [hδ, sq_nonneg ((S.card : ℝ) - 0)]
    · exact Finset.card_pos.mp h
  obtain ⟨y₀, -, hy₀max⟩ := T.exists_max_image (fun e => e.2.1) hne
  refine ⟨y₀, ?_, ?_⟩
  · -- Average argument: sum over y of counts is T.card.
    by_contra hlt
    push Not at hlt
    have hsum : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1)
        (fun e _ => Finset.mem_univ _)]
    have hb : ∀ y : S, (T.filter (fun e => e.2.1 = y)).card < δ * (S.card : ℝ) := by
      intro y
      have := hy₀max y (Finset.mem_univ y)
      have hlt' : ((T.filter (fun e => e.2.1 = y)).card : ℝ) < δ * (S.card : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast this) hlt
      exact hlt'
    have hbc : ∀ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) < δ * (S.card : ℝ) := hb
    have hsumR : ((∑ y : S, (T.filter (fun e => e.2.1 = y)).card : ℕ) : ℝ) = (T.card : ℝ) := by
      rw [hsum]
    have hlt2 : (T.card : ℝ) < (S.card : ℝ) * (δ * (S.card : ℝ)) := by
      rw [← hsumR, Finset.cast_sum]
      calc (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ))
          < ∑ _y : S, δ * (S.card : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty
            · exact ⟨⟨Classical.arbitrary S, by
                by_contra hc
                push Not at hc
                have : S.card = 0 := Finset.card_eq_zero.mpr hc
                omega⟩⟩
            · intro y _
              exact hbc y
        _ = (S.card : ℝ) * (δ * (S.card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    nlinarith [hTcard, hlt2]
  · -- Injectivity: distinct edges with same second point have distinct first points.
    apply Finset.card_image_of_injective
    intro e₁ he₁ e₂ he₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    have h1 : e₁.2.1 = e₂.2.1 := by
      rw [← he₁.2, ← he₂.2]
    apply hTinj he₁.1 he₂.1
    rw [hfeq, h1]

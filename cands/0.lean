import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ
  refine ⟨1, 1/2, by norm_num, 0, ?_⟩
  intro W1 W2 W3 _ _ _ _ _ C hC _
  refine ⟨MvPolynomial.X 0, ?_, ?_, ?_⟩
  · exact MvPolynomial.X_ne_zero 0
  · rw [MvPolynomial.totalDegree_X]
  · have hsub : (W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) (MvPolynomial.X 0) = 0)
        = (W1 ∪ W2 ∪ W3).filter (fun p => p 0 = 0) := by
      apply Finset.filter_congr
      intro p _
      simp [MvPolynomial.eval_X]
    rw [hsub]
    have hle : ((W1 ∪ W2 ∪ W3).filter (fun p => p 0 = 0)).card
        ≤ (W1 ∪ W2 ∪ W3).card := Finset.card_filter_le _ _
    have : (1/2 : ℝ) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) := by
      have : (0:ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans this (by exact_mod_cast hle)

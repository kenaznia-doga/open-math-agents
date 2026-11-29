import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H3 := by
  intro C ρ hρ
  refine ⟨0, 1, by norm_num, 0, ?_⟩
  intro W B U1 U2 U3 hW hNC hBW hBcard hU1 hU2 hU3 hd12 hd13 hd23 A2 hA2card hA2ne hA2deg hA2line
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (A2.card : ℝ) := lt_of_lt_of_le (by positivity) hA2card
    exact_mod_cast h)
  obtain ⟨-, p₁, -, p₂, -, p₃, -, -, -, -, -, -, -, -, -⟩ := hA2line L hL
  refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, ?_⟩
  · simp
  · have h := Finset.card_le_card
      (Finset.filter_subset (fun p : ℝ² => MvPolynomial.eval (fun i => p i) (MvPolynomial.X 0) = 0) W)
    have h2 : (1 : ℝ) * (W.card : ℝ) ≤ (W.card : ℝ) := by rw [one_mul]
    linarith

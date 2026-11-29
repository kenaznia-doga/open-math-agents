import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ
  refine ⟨1, 1, by norm_num, 0, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hNC C hC hCmem
  by_cases hU : (W1 ∪ W2 ∪ W3).card = 0
  · have hzero : ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) (MvPolynomial.X 0) = 0)).card = 0 := by
      rw [hU]; simp
    refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, ?_⟩
    · simp
    · rw [hU, hzero]; simp
  · exfalso
    have hpos : 0 < (W1 ∪ W2 ∪ W3).card := Nat.pos_of_ne_zero hU
    have hne1 : W1.Nonempty := by
      rcases Finset.eq_empty_or_nonempty W1 with h | h
      · rw [h] at hpos
        simp only [Finset.empty_union] at hpos
        rcases Finset.eq_empty_or_nonempty W2 with h2 | h2
        · rw [h2] at hpos; simp at hpos
        · obtain ⟨q, hq⟩ := h2
          have : q ∈ W1 ∪ W2 ∪ W3 := Finset.mem_union_left _ (Finset.mem_union_right _ hq)
          exact absurd hpos (by simp [Finset.eq_empty_iff_forall_notMem.mp h])
      · exact h
    obtain ⟨p, hp⟩ := hne1
    have hCne : C.Nonempty := by
      rcases Finset.eq_empty_or_nonempty C with h | h
      · rw [h, Finset.card_empty] at hC
        have hposR : (0 : ℝ) < δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 := by
          have : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by exact_mod_cast hpos
          positivity
        linarith
      · exact h
    obtain ⟨e, he⟩ := hCne
    obtain ⟨hnot, x, y, z, hx, hy, hz, hznot⟩ := hCmem e he
    exact hznot (by
      have hxW : (x : ℝ²) ∈ W1 := x.2
      have hyW : (y : ℝ²) ∈ W2 := y.2
      have hzW : (z : ℝ²) ∈ W3 := z.2
      exact hz)

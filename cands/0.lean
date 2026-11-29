import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H1

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1
  intro η hη n U V W hW Q hQ
  by_contra hcon
  push_neg at hcon
  have hsub : Q ⊆ W.biUnion (fun z₀ => Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])) := by
    intro q hq
    obtain ⟨-, -, -, -, z, hz, h1, h2, h3, h4, h5, h6⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hq, h1, h2, h3, h4, h5, h6⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : (Q.card : ℝ) ≤ ∑ z₀ ∈ W, ((Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) := by
    exact_mod_cast hc
  have hb : ∑ z₀ ∈ W, ((Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤
      ∑ _z ∈ W, η * (n : ℝ) ^ 2 := Finset.sum_le_sum hcon
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  have hWn : (W.card : ℝ) ≤ n := by exact_mod_cast hW
  have hm : (W.card : ℝ) * (η * (n : ℝ) ^ 2) ≤ n * (η * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hWn (by positivity)
  have h3 : (n : ℝ) * (η * (n : ℝ) ^ 2) = η * (n : ℝ) ^ 3 := by ring
  linarith

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H1.leaf

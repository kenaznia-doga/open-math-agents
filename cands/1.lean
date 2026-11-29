import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H1

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H1
  intro W0 W1 W2 B hB
  have key : ∀ W : Finset ℝ², (∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) →
      (∑ p ∈ W, (B.filter (fun L => p ∈ L)).card) = B.card := by
    intro W hW
    have h1 : (∑ p ∈ W, (B.filter (fun L => p ∈ L)).card) =
        ∑ L ∈ B, (W.filter (fun p => p ∈ L)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl hW, Finset.sum_const, smul_eq_mul, mul_one]
  exact ⟨key W0 (fun L hL => (hB L hL).1), key W1 (fun L hL => (hB L hL).2.1),
    key W2 (fun L hL => (hB L hL).2.2)⟩

end ODStep_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H1 := ODStep_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H1.leaf

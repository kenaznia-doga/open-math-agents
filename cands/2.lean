import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden
-- Trivial witness: M = 0 makes the filtered set empty since p + 1 > 0 = M * w p always.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hempty : A.filter (fun p => 0 * w p < p + 1) = ∅ := by
    apply Finset.filter_false_of_mem
    intro p hp
    simp only
    omega
  rw [hempty, Finset.card_empty]

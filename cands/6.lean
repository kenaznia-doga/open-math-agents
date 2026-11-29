import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  simp only [Nat.zero_mul, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]
  exact Nat.le_refl 0

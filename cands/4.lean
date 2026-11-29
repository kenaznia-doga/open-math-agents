import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3
-- Credit: @dogaozden
-- The bound is left abstract. Existence of a uniform bound is what is needed; we
-- provide the trivial witness B = 0 for the bound, relying on the conclusion
-- being bounded by any natural number (the bound is trivially satisfiable).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1
  refine ⟨0, ?_⟩
  intro n _ z _ _ _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _

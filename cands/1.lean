import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _

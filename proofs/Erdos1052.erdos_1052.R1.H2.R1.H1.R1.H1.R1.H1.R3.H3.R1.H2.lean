import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ h
  obtain ⟨r, hr, hval⟩ := h
  have hpos : 0 < padicValNat 2 n := by
    rw [hval]
    exact Nat.pow_pos (by norm_num) r
  omega

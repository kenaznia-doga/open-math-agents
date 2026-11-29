import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ t ht
  have h2 : 0 < 2 ^ t := by positivity
  have hle : 2 ^ t ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) ht
  omega

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  refine ⟨0, ?_⟩
  intro a hroots Q hdisj hbal
  by_contra h
  push_neg at h
  omega

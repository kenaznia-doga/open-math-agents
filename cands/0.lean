import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hbig hmod
  refine ⟨1, 2, by norm_num, ?_⟩
  norm_num
  -- need 2 | (2^(2q)+1)/5, i.e. 10 | 2^(2q)+1, impossible since 2^(2q)+1 is odd
  omega

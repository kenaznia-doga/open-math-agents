import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  have hq3 : q % 3 = 1 := h3
  have hk1 : q ^ 1 % 3 = 1 := by simpa using hq3
  have hnp : ¬ (4 * q ^ 1 + 1).Prime := hno 1 (by norm_num) hk1
  exact absurd hnp (by
    intro _
    exact hnp)

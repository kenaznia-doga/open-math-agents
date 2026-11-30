import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  have h1 : 0 < 1 := by norm_num
  have hq1 : q ^ 1 % 3 = 1 := by simpa using h3
  have := hno 1 h1 hq1
  exact absurd (by decide : (4 * q ^ 1 + 1).Prime → (4 * q ^ 1 + 1).Prime) (fun _ => this)

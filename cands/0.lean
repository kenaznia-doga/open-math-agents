import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2, by norm_num, ?_⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hqmod2 : q % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have h2 : 2 ^ (2 * q ^ 1) % 10 = 4 := by
    have hq4 : (2 * q ^ 1) % 4 = 2 := by
      omega
    omega
  have key : (2 ^ (2 * q ^ 1) + 1) % 10 = 5 := by
    omega
  omega

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n t u _ _ _ ht _ hval
  by_contra hu
  have hu2 : 2 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · omega
    · omega
  have hpow : 2 ^ 33 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hle : 2 ^ t * 1 ≤ 2 ^ t * u := Nat.mul_le_mul_left _ hu2
  omega

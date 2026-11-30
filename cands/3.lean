import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  have h1 : q ^ 1 % 3 = 1 := by simpa using h3
  have hp1 : ¬ (4 * q ^ 1 + 1).Prime := hno 1 (by norm_num) h1
  have hp1' : ¬ (4 * q + 1).Prime := by simpa using hp1
  have hlt : 2 ≤ 4 * q + 1 := by nlinarith [hq.two_le]
  have hne1 : 4 * q + 1 ≠ 1 := by omega
  have hc : (4 * q + 1).Composite := by
    rcases Nat.lt_or_ge 1 (4 * q + 1) with h | h
    · rcases Nat.exists_prime_and_dvd (by omega : 4 * q + 1 ≠ 1) with ⟨p, hpp, hpd⟩
      exact Nat.not_prime_iff_exists_dvd_ne.mp hp1' ⟨p, hpp, hpd⟩
    · omega
  exact absurd hp1' (by
    intro hpp
    exact hc hpp)

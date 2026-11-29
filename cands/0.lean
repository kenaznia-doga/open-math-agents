import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  refine ⟨1, 3, by norm_num, ?_⟩
  have hpow : q ^ 1 = q := pow_one q
  rw [hpow]
  have h2q : 2 ^ (2 * q) = 4 ^ q := by
    rw [show 2 * q = q * 2 by ring, pow_mul]
  rw [h2q]
  have hq4 : q % 4 = 1 := by omega
  have h4q3 : 4 ^ q % 3 = 1 := by
    rw [Nat.pow_mod]
    simp
  have h4q5 : 4 ^ q % 5 = 4 := by
    rw [Nat.pow_mod]
    have hcyc : 4 ^ q % 5 = 4 ^ (q % 4) % 5 := by
      rw [Nat.pow_mod]
      congr 1
      omega
    rw [hcyc, hq4]
    norm_num
  have h15 : (4 ^ q + 1) % 15 = 5 := by
    have h3 : (4 ^ q + 1) % 3 = 2 := by
      rw [Nat.add_mod, h4q3]
      norm_num
    have h5 : (4 ^ q + 1) % 5 = 0 := by
      rw [Nat.add_mod, h4q5]
      norm_num
    omega
  have hdvd15 : 15 ∣ 4 ^ q + 1 := by
    have : (4 ^ q + 1) % 15 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  obtain ⟨t, ht⟩ := hdvd15
  have hdvd : 3 ∣ (4 ^ q + 1) / 5 := by
    rw [ht]
    have : 15 * t / 5 = 3 * t := by omega
    rw [this]
    exact dvd_mul_right 3 t
  exact hdvd

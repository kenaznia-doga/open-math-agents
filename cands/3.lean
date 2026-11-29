import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 4 ^ q + 1 := by
    have hq1 : q = 2 * (q / 2) + 1 := by omega
    rw [hq1, pow_add, pow_mul]
    have h16 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
    have hpow : (16 : ℕ) ^ (q / 2) ≡ 1 ^ (q / 2) [MOD 5] := Nat.ModEq.pow (q / 2) h16
    rw [one_pow] at hpow
    have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 hpow
    have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
      have h := hmul.add_right 1
      rw [show 4 * 1 + 1 = 5 from rfl] at h
      exact h
    have hd := Nat.ModEq.dvd hgoal
    rw [show (4 ^ 2) ^ (q / 2) * 4 ^ 1 + 1 = 4 * 16 ^ (q / 2) + 1 from by
      rw [show (4 : ℕ) ^ 2 = 16 from rfl, pow_one, mul_comm]] at hd
    exact hd
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one]
    have : (2 : ℕ) ^ (2 * q) = 4 ^ q := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [this]
  rw [hpow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd)

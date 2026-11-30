import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have hq0 : q ≠ 0 := by omega
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hmod : (4 : ℕ) ^ q % 5 = 4 := by
    have h := (show (4 : ℕ) ≡ 4 [MOD 5] from by decide).pow q
    rw [Nat.ModEq] at h
    have hq' : q = 4 * (q / 4) + 3 := by omega
    calc 4 ^ q % 5 = 4 ^ (4 * (q / 4) + 3) % 5 := by rw [hq']
      _ = (4 ^ 4) ^ (q / 4) * 4 ^ 3 % 5 := by rw [pow_add, pow_mul]
      _ = 1 ^ (q / 4) * 4 ^ 3 % 5 := by
            have : (4 : ℕ) ^ 4 % 5 = 1 := by decide
            rw [show (4 ^ 4) ^ (q / 4) * 4 ^ 3 % 5
                  = ((4 ^ 4) ^ (q / 4) % 5) * (4 ^ 3 % 5) % 5 from by
                  rw [Nat.mul_mod, Nat.pow_mod]]
            rw [Nat.pow_mod, this]
            simp
      _ = 4 := by decide
  omega

private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hq' : q = 2 * (q / 2) + 1 := by omega
  have hmod : (4 : ℕ) ^ q % 3 = 1 := by
    calc 4 ^ q % 3 = 4 ^ (2 * (q / 2) + 1) % 3 := by rw [hq']
      _ = (4 ^ 2) ^ (q / 2) * 4 ^ 1 % 3 := by rw [pow_add, pow_mul]
      _ = 1 ^ (q / 2) * 4 % 3 := by
            have : (4 : ℕ) ^ 2 % 3 = 1 := by decide
            rw [show (4 ^ 2) ^ (q / 2) * 4 ^ 1 % 3
                  = ((4 ^ 2) ^ (q / 2) % 3) * (4 ^ 1 % 3) % 3 from by
                  rw [Nat.mul_mod, Nat.pow_mod]]
            rw [Nat.pow_mod, this]
            simp
      _ = 1 := by decide
  omega

private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

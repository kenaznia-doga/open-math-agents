import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h2q]
  have h : (4 : ℕ) ^ q ≡ 1 [MOD 3] := by
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    exact h4.pow q
  rw [Nat.ModEq] at h
  omega

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h2q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h2q]
  have h4' : (4 : ℕ) ≡ (-1) [MOD 5] := by decide
  have hq' : (4 : ℕ) ^ q ≡ (-1 : ℕ) ^ q [MOD 5] := h4'.pow q
  have hodd : (-1 : ℕ) ^ q = 4 := by
    have hqeq : q = 2 * (q / 2) + 1 := by omega
    rw [hqeq, pow_add, pow_mul]
    norm_num
  rw [hodd] at hq'
  rw [Nat.ModEq] at hq'
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h3 : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [← ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

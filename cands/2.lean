import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- 2^(2*q) is congruent to 1 modulo 3 for any q. -/
private theorem two_pow_two_mul_mod_three (q : ℕ) : 2 ^ (2 * q) % 3 = 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have := h4.pow q
  rw [Nat.ModEq] at this
  simpa using this

/-- 4^q ≡ 4 mod 5 when q is odd. -/
private theorem four_pow_mod_five (q : ℕ) (hq : q % 2 = 1) : 4 ^ q % 5 = 4 := by
  have hq' : q = 2 * (q / 2) + 1 := by omega
  conv => lhs; rw [hq']
  rw [pow_add, pow_mul]
  norm_num

/-- 5 divides 2^(2*q)+1 when q is odd. -/
private theorem five_dvd (q : ℕ) (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have := four_pow_mod_five q hq
  omega

/-- (2^(2*q)+1)/5 is congruent to 2 modulo 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd q hq2
  have hmod := two_pow_two_mul_mod_three q
  obtain ⟨t, ht⟩ := h5
  have hval : 2 ^ (2 * q) + 1 = 5 * t := by rw [ht]
  rw [hval, Nat.mul_div_cancel_left t (by norm_num : 0 < 5)]
  have : 5 * t % 3 = 2 := by rw [← hval]; omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

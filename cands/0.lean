import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- 5 divides 4^n + 1 when n is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hmod : 4 ^ q % 5 = 4 := by
    have h : (4 : ℕ) ^ q ≡ 4 ^ (q % 4) [MOD 5] := by
      have hq' : q = 4 * (q / 4) + q % 4 := by omega
      conv => lhs; rw [hq']
      rw [pow_add, pow_mul]
      exact Nat.ModEq.pow _ (by decide)
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hq4 with h4' | h4'
    · rw [h4'] at h; simpa using h
    · rw [h4'] at h; simpa using h
  omega

/-- 4^q + 1 is congruent to 2 mod 3 when q is odd. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 2 = 1) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hmod : 4 ^ q % 3 = 1 := by
    have h : (4 : ℕ) ^ q ≡ 4 ^ (q % 2) [MOD 3] := by
      have hq' : q = 2 * (q / 2) + q % 2 := by omega
      conv => lhs; rw [hq']
      rw [pow_add, pow_mul]
      exact Nat.ModEq.pow _ (by decide)
    rw [hq] at h
    simpa using h
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have hmod := four_pow_mod_three hq2
  obtain ⟨t, ht⟩ := h5
  have h5t : 5 * t = 2 ^ (2 * q) + 1 := ht
  have hdiv : (2 ^ (2 * q) + 1) / 5 = t := by
    rw [← h5t]; exact Nat.mul_div_cancel_left t (by norm_num)
  rw [hdiv]
  have : (5 * t) % 3 = 2 := by rw [h5t]; exact hmod
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

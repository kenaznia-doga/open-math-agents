import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- 2^(2*q) ≡ 1 mod 3 for any q. -/
private theorem two_pow_mod_three (q : ℕ) : 2 ^ (2 * q) % 3 = 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) % 3 = 1 := by norm_num
  have := Nat.pow_mod 4 q 3
  rw [h4] at this
  rw [this]
  simp

/-- For q with q % 8 = 3, 5 divides 4^q + 1. -/
private theorem five_dvd (q : ℕ) (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have hq4 : q % 4 = 3 := by omega
  have h4 : (4 : ℕ) % 5 = 4 := by norm_num
  have hpow : 4 ^ q % 5 = 4 := by
    have := Nat.pow_mod 4 q 5
    rw [h4] at this
    -- 4^q ≡ 4^q mod 5; need 4^q mod 5 = 4
    have hq' : q = 4 * (q / 4) + 3 := by omega
    rw [hq', pow_add, pow_mul]
    have : 4 ^ 4 % 5 = 1 := by norm_num
    have h1 : (4 ^ 4) ^ (q / 4) % 5 = 1 := by
      rw [Nat.pow_mod]
      rw [this]
      simp
    have h2 : 4 ^ 3 % 5 = 4 := by norm_num
    have := Nat.mul_mod ((4 ^ 4) ^ (q / 4)) (4 ^ 3) 5
    rw [h1, h2] at this
    exact this
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q % 8 = 3. -/
private theorem quotient_mod_three (q : ℕ) (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd q hq
  have hmod := two_pow_mod_three q
  obtain ⟨t, ht⟩ := h5
  have : 5 * t % 3 = 2 := by rw [← ht]; omega
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three q hq8
  · simp only [pow_one]
    exact dvd_rfl

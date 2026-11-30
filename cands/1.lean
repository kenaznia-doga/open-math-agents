import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- 2^(2q) = 4^q. -/
private theorem two_pow_eq_four_pow (q : ℕ) : 2 ^ (2 * q) = 4 ^ q := by
  rw [pow_mul]

/-- For q congruent to 3 mod 8, 4^q is congruent to 1 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (4 ^ q) % 3 = 1 := by
  have h4 : (4 : ℕ) % 3 = 1 := by norm_num
  have h : (4 ^ q) % 3 = ((4 % 3) ^ q) % 3 := Nat.pow_mod ..
  rw [h, h4]
  simp

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have h4 : (4 : ℕ) % 5 = 4 := by norm_num
  have h : (4 ^ q) % 5 = ((4 % 5) ^ q) % 5 := Nat.pow_mod ..
  rw [h, h4]
  -- 4^q mod 5 where q odd
  have hq' : q = 2 * (q / 2) + 1 := by omega
  rw [hq', pow_add, pow_mul]
  norm_num

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((4 ^ q + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 4 ^ q + 1 := five_dvd hq2
  obtain ⟨t, ht⟩ := h5
  have hmod : (4 ^ q + 1) % 3 = 2 := by
    have h := four_pow_mod_three hq
    omega
  have ht3 : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
  have : t % 3 = 1 := by omega
  rw [Nat.div_eq_of_eq_mul_left (by norm_num : (0:ℕ) < 5) ht.symm]
  -- (5*t)/5 = t
  rw [Nat.mul_div_cancel_left t (by norm_num : (0:ℕ) < 5)]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.two_pow_eq_four_pow]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

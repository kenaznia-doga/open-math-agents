import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- The number 4^q + 1 is congruent to 2 mod 3 when q is odd. -/
private theorem four_pow_mod_three {q : ℕ} (hq2 : q % 2 = 1) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have hq : 2 * q % 2 = 0 := by omega
    rw [show 2 ^ (2 * q) = 4 ^ q by rw [pow_mul]]
    have h4 : (4 : ℕ) % 3 = 1 := by norm_num
    rw [Nat.pow_mod]
    rw [h4]
    simp
  omega

/-- The quotient (4^q + 1)/5 is an integer when q is odd, and congruent to 2 mod 3
    when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
    rw [show 2 ^ (2 * q) = 4 ^ q by rw [pow_mul]]
    have hq4 : q % 4 = 3 := by omega
    have h4 : (4 : ℕ) % 5 = 4 := by norm_num
    have hpow : 4 ^ q % 5 = 4 := by
      rw [Nat.pow_mod, h4]
      have : q = 4 * (q / 4) + 3 := by omega
      rw [this]
      rw [pow_add, pow_mul]
      simp only [Nat.mul_mod]
      norm_num
    omega
  have hmod := four_pow_mod_three hq2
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

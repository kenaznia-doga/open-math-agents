import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- If q % 8 = 3 then 4^q ≡ 4 [MOD 5], so 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have hpow : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [hpow]
  obtain ⟨m, hm⟩ : ∃ m, q = 4 * m + 3 := ⟨q / 4, by omega⟩
  rw [hm, show (4:ℕ) ^ (4 * m + 3) = (4^4)^m * 4^3 by rw [pow_add, pow_mul]]
  have h1 : (4 : ℕ) ^ 4 = 256 := by norm_num
  have h64 : (4 : ℕ) ^ 3 = 64 := by norm_num
  rw [h1, h64]
  have h256 : (256 : ℕ) % 5 = 1 := by norm_num
  have hm1 : (256 : ℕ) ^ m % 5 = 1 := by
    have h := Nat.ModEq.pow m (show (256:ℕ) ≡ 1 [MOD 5] by decide)
    rw [Nat.ModEq] at h
    simpa using h
  rw [Nat.mul_mod, hm1]
  norm_num

/-- If q % 8 = 3 then 4^q + 1 ≡ 2 [MOD 3]. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have hpow : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [hpow]
  have : (4 : ℕ) ^ q % 3 = 1 := by
    have h := Nat.ModEq.pow q (show (4:ℕ) ≡ 1 [MOD 3] by decide)
    rw [Nat.ModEq] at h
    simpa using h
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 modulo 3 when q % 8 = 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have hq3 : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [← ht, Nat.mul_div_cancel_left t (by norm_num : (0:ℕ) < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

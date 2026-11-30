import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- 4^q = 2^(2*q). -/
private theorem four_pow_eq (q : ℕ) : (4 : ℕ) ^ q = 2 ^ (2 * q) := by
  rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul]

/-- For odd q, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hmod : 4 ^ q % 5 = 4 := by
    rcases hq4 with h | h
    · calc 4 ^ q % 5 = 4 ^ (q % 4) % 5 := by
            conv_lhs => rw [show q = 4 * (q / 4) + q % 4 from by omega]
            rw [pow_add, pow_mul]
            simp only [show (4:ℕ)^4 = 256 from by norm_num]
            omega
         _ = 4 := by rw [h]; norm_num
    · calc 4 ^ q % 5 = 4 ^ (q % 4) % 5 := by
            conv_lhs => rw [show q = 4 * (q / 4) + q % 4 from by omega]
            rw [pow_add, pow_mul]
            simp only [show (4:ℕ)^4 = 256 from by norm_num]
            omega
         _ = 4 := by rw [h]; norm_num
  omega

/-- 4^q ≡ 1 mod 3 since 4 ≡ 1 mod 3. -/
private theorem four_pow_mod_three (q : ℕ) : 4 ^ q % 3 = 1 := by
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hp := h.pow q
  rw [Nat.ModEq] at hp
  simpa using hp

/-- For q ≡ 3 mod 8, (4^q + 1)/5 ≡ 2 mod 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (4 ^ q + 1) / 5 % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 4 ^ q + 1 := five_dvd hq2
  have hmod : (4 ^ q + 1) % 3 = 2 := by
    have h := four_pow_mod_three q
    omega
  obtain ⟨t, ht⟩ := h5
  have h3 : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [ht]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.four_pow_eq]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

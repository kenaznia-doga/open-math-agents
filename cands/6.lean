import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMASol1052H2

/-- If q ≡ 3 mod 8 then q is odd. -/
private theorem odd_of_mod8 {q : ℕ} (hq : q % 8 = 3) : q % 2 = 1 := by omega

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq0 : q ≠ 0 := by omega
  have hpow : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [hpow]
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have h := h4.pow q
  have hq4 : 4 ^ q % 5 = 4 := by
    have := h
    rw [Nat.ModEq] at this
    rw [show (4:ℕ)^q % 5 = 4 % 5 by exact this]
    omega
  omega

/-- 4^q ≡ 1 mod 3 for any q, since 4 ≡ 1 mod 3. -/
private theorem four_pow_mod_three (q : ℕ) : 4 ^ q % 3 = 1 := by
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have h := h4.pow q
  rw [Nat.ModEq] at h
  rw [one_pow] at h
  exact h

/-- (4^q + 1)/5 ≡ 2 mod 3 when 5 ∣ 4^q + 1. -/
private theorem quotient_mod_three {q : ℕ} (h5 : 5 ∣ 2 ^ (2 * q) + 1) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hpow : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [hpow] at h5 ⊢
  have hmod : (4 ^ q + 1) % 3 = 2 := by
    have := four_pow_mod_three q
    omega
  obtain ⟨t, ht⟩ := h5
  have ht3 : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht1 : t % 3 = 1 := by omega
  rw [Nat.mul_div_cancel' h5]
  exact ht1

end OMASol1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · simp only [pow_one]
    exact OMASol1052H2.quotient_mod_three
      (OMASol1052H2.five_dvd (OMASol1052H2.odd_of_mod8 hq8))
  · simp only [pow_one]
    exact dvd_rfl

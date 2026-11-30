import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 2^(2q) is congruent to 1 mod 3. -/
private theorem two_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q)) % 3 = 1 := by
  have hq2 : q % 2 = 1 := by omega
  have hq0 : q ≠ 0 := by omega
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hpow : (4 ^ q) ≡ 1 ^ q [MOD 3] := h4.pow q
  have h2q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h2q]
  rw [Nat.ModEq] at hpow
  simpa using hpow

/-- For q congruent to 3 mod 8, 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h := two_pow_mod_three hq
  omega

/-- For q congruent to 3 mod 8, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) :
    5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have h2q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h2q]
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hpow : (4 ^ q) ≡ 4 ^ q [MOD 5] := Nat.ModEq.refl _
  have hq' : 4 ^ q % 5 = 4 := by
    have h4' : (4 : ℕ) ≡ -1 [MOD 5] := by decide
    have h := h4'.pow q
    rw [Nat.ModEq] at h
    rw [h]
    have : q % 2 = 1 := by omega
    rw [show (-1 : ℤ) ^ q = -1 by
      rw [Odd.neg_one_pow]
      rw [Nat.odd_iff]
      omega]
    simp
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h5t : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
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

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q ≡ 3 mod 8, we have 4^q ≡ 4 mod 5, hence 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have hpow : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [hpow]
  have h4 : (4 : ℕ) ^ q % 5 = 4 := by
    have hq' : q = 4 * (q / 4) + 3 := by omega
    rw [hq', pow_add, pow_mul]
    have h16 : (4 : ℕ) ^ 4 % 5 = 1 := by norm_num
    have : ((4:ℕ)^4) ^ (q/4) % 5 = 1 := by
      rw [← Nat.pow_mod]
      rw [h16]
      simp
    rw [this]
    norm_num
  omega

/-- For q ≡ 3 mod 8, we have 2^(2q) ≡ 1 mod 3. -/
private theorem pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have hpow : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [hpow]
  have h4 : (4 : ℕ) ^ q % 3 = 1 := by
    have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have h := this.pow q
    rw [Nat.ModEq] at h
    simpa using h
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q ≡ 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have hdiv : (2 ^ (2 * q) + 1) / 5 = t := by
    rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  rw [hdiv]
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

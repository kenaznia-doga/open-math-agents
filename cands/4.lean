import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 4^q ≡ 4 mod 5, so 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have h4q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4q]
  have h : (4 : ℕ) ^ q % 5 = 4 := by
    have hbase : (4 : ℕ) ≡ 4 [MOD 5] := by decide
    have hpow := hbase.pow q
    rw [Nat.ModEq] at hpow
    rw [hpow]
    omega
  omega

/-- For q congruent to 3 mod 8, 4^q ≡ 1 mod 3. -/
private theorem three_mod {q : ℕ} : (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h4q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4q]
  have hbase : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hpow := hbase.pow q
  rw [Nat.ModEq] at hpow
  rw [hpow]
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q ≡ 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  obtain ⟨t, ht⟩ := five_dvd hq
  have hmod := three_mod (q := q)
  have ht3 : t % 3 = 1 := by
    have : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
    omega
  rw [ht, Nat.mul_div_cancel_left t (by norm_num : (0:ℕ) < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

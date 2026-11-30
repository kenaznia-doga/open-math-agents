import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 2^(2*q) is congruent to 1 mod 3. -/
private theorem two_pow_mod_three {q : ℕ} :
    (2 ^ (2 * q)) % 3 = 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  induction q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rw [Nat.mul_mod, ih]
    decide

/-- For q congruent to 3 mod 8, 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h := two_pow_mod_three (q := q)
  omega

/-- For q odd, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq2 : q % 2 = 1) :
    5 ∣ 2 ^ (2 * q) + 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have hq' : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  obtain ⟨m, rfl⟩ := hq'
  have h4 : (4 : ℕ) ^ (2 * m + 1) = 4 * 16 ^ m := by
    rw [pow_succ, pow_mul]; ring
  rw [h4]
  have : (16 : ℕ) ≡ 1 [MOD 5] := by decide
  have h16 : 16 ^ m % 5 = 1 := by
    have := this.pow m
    rw [Nat.ModEq] at this
    simpa using this
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq8 : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have hmod := four_pow_mod_three (q := q)
  obtain ⟨t, ht⟩ := h5
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [← ht]
  rw [Nat.mul_div_cancel_left t (by norm_num : 0 < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

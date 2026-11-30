import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 2^(2*q) is congruent to 1 mod 3. -/
private theorem two_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q)) % 3 = 1 := by
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have h := h4.pow q
  rw [Nat.ModEq] at h
  have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [he]
  rw [one_pow] at h
  omega

/-- For q congruent to 3 mod 8, 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h := two_pow_mod_three hq
  omega

/-- For q congruent to 3 mod 8, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [he]
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have h := h4.pow q
  rw [Nat.ModEq] at h
  have hq' : 4 ^ q % 5 = 4 := by
    have := h
    omega
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have hdiv : (2 ^ (2 * q) + 1) / 5 = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t (by norm_num)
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

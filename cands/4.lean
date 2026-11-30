import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q congruent to 3 mod 8, 2^(2q) = 4^q is 1 mod 3, so 4^q + 1 is 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [e]
    have h4 : (4 : ℕ) % 3 = 1 := by norm_num
    rw [Nat.pow_mod]
    rw [h4]
    simp
  omega

/-- 5 divides 4^q + 1 for q odd, and the quotient is 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
    have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [e]
    have hq4 : q % 4 = 3 := by omega
    have h4 : (4 : ℕ) % 5 = 4 := by norm_num
    rw [Nat.pow_mod, h4]
    have : 4 ^ q % 5 = 4 := by
      induction q using Nat.strong_induction_on with
      | h q ih =>
        rcases Nat.eq_zero_or_pos q with hq0 | hqpos
        · subst hq0; norm_num
        · rcases Nat.lt_or_ge q 2 with h | h
          · interval_cases q; norm_num
          · have hstep : 4 ^ q = 4 * 4 ^ (q - 1) := by
              rw [show q = (q-1)+1 by omega, pow_succ]
            rw [hstep, Nat.mul_mod, ih (q-1) (by omega) (by omega)]
            norm_num
    rw [this]
    norm_num
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have ht2 : t % 3 = 1 := by
    have : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
    omega
  have hdiv : (2 ^ (2 * q) + 1) / 5 = t := by rw [← ht]; simp
  rw [hdiv]
  exact ht2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

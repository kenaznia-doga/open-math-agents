import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q congruent to 3 mod 8, the number 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [e]
    have h : (4 : ℕ) ^ q % 3 = 1 := by
      have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      exact this.pow q |>.eq
    exact h
  omega

/-- The quotient (4^q + 1)/5 is an integer when q is odd, and congruent to 2 mod 3
    when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
    have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [e]
    have hq4 : q % 4 = 3 := by omega
    have h : (4 : ℕ) ^ q % 5 = 4 := by
      have hq4' : q = 4 * (q / 4) + 3 := by omega
      rw [hq4']
      rw [pow_add, pow_mul]
      have h16 : (4 : ℕ) ^ 4 % 5 = 1 := by decide
      have : (4 ^ 4) ^ (q / 4) % 5 = 1 := by
        rw [show (4 ^ 4 : ℕ) = 256 from by norm_num]
        have : (256 : ℕ) % 5 = 1 := by norm_num
        rw [← Nat.pow_mod]
        induction q / 4 with
        | zero => simp
        | succ n ih => rw [pow_succ, Nat.mul_mod, ih, this]; norm_num
      rw [Nat.mul_mod, this, Nat.pow_mod]
      norm_num
    omega
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [← ht, Nat.mul_div_cancel_left t (by norm_num : 0 < 5)]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

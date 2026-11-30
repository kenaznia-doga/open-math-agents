import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := forall q : Nat, q.Prime -> 1200 < q -> q%8=3 ->
--   exists k x : Nat, x%3=2 and x | (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- 4^q is congruent to 1 mod 3 for every q. -/
private theorem four_pow_mod_three (q : ℕ) : 4 ^ q % 3 = 1 := by
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have := h.pow q
  rw [Nat.ModEq] at this
  simpa using this

/-- 4^q is congruent to 4 mod 5 when q is odd. -/
private theorem four_pow_mod_five {q : ℕ} (hq : q % 2 = 1) : 4 ^ q % 5 = 4 := by
  have hq0 : q ≠ 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, q = 2 * s + 1 := ⟨q / 2, by omega⟩
  subst hs
  rw [pow_add, pow_mul]
  have h16 : (4 : ℕ) ^ 2 % 5 = 1 := by decide
  have h1 : ((4 : ℕ) ^ 2) ^ s % 5 = 1 := by
    have : ((4 : ℕ) ^ 2) ^ s ≡ 1 ^ s [MOD 5] := by
      apply Nat.ModEq.pow
      rw [Nat.ModEq]
      exact h16
    rw [Nat.ModEq] at this
    simpa using this
  have h4 : (4 : ℕ) ^ 1 % 5 = 4 := by decide
  calc (4 : ℕ) ^ (2 * s) * 4 ^ 1 % 5
      = (((4 : ℕ) ^ 2) ^ s * 4) % 5 := by rw [pow_mul, pow_one]
    _ = (((4 : ℕ) ^ 2) ^ s % 5) * (4 % 5) % 5 := by rw [Nat.mul_mod]
    _ = 4 := by rw [h1]; norm_num

/-- The quotient (4^q + 1)/5 is an integer when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have := four_pow_mod_five hq
  omega

/-- For q congruent to 3 mod 8, (4^q + 1)/5 is congruent to 2 mod 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((4 ^ q + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 4 ^ q + 1 := five_dvd hq2
  have hmod : (4 ^ q + 1) % 3 = 2 := by
    have h := four_pow_mod_three q
    omega
  obtain ⟨t, ht⟩ := h5
  have h3 : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
  have : t % 3 = 1 := by omega
  rw [Nat.div_eq_of_eq_mul_left (by norm_num : (0:ℕ) < 5) ht.symm]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (4 ^ q + 1) / 5, ?_, ?_⟩
  · have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
    simpa [pow_one, show 2 * q = 2 * q from rfl, pow_mul] using h
  · simp only [pow_one]
    exact dvd_rfl

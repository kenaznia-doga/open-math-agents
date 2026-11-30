import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q congruent to 3 mod 8, 2^(2q) is congruent to 1 mod 3. -/
private theorem pow_two_mul_mod_three {q : ℕ} (hq : q % 8 = 3) :
    2 ^ (2 * q) % 3 = 1 := by
  have hq2 : q % 2 = 1 := by omega
  have heq : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [heq]
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hp := h.pow q
  rw [Nat.ModEq] at hp
  simpa using hp

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have heq : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [heq]
  have hq4 : q % 4 = 3 := by omega
  have h : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hp := h.pow q
  rw [Nat.ModEq] at hp
  have hq' : 4 ^ q % 5 = 4 := by omega
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := pow_two_mul_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h2 : 5 * t % 3 = 2 := by rw [← ht]; omega
  have h3 : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

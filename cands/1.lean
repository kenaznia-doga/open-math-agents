import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q congruent to 3 mod 8, 2^(2q) is congruent to 1 mod 3. -/
private theorem two_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    2 ^ (2 * q) % 3 = 1 := by
  have hq2 : q % 2 = 1 := by omega
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have h2 := h4.pow q
  rw [Nat.ModEq] at h2
  simpa using h2

/-- For q congruent to 3 mod 8, 5 divides 2^(2q) + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) :
    5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have h2 := h4.pow q
  rw [Nat.ModEq] at h2
  have hq' : 4 ^ q % 5 = 4 := by
    have h3 := h2
    rw [show (4:ℕ)^q % 5 = 4 % 5 from h3]
    omega
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := two_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have hsum : 2 ^ (2 * q) + 1 = 5 * t := ht.symm
  have h53 : (5 * t) % 3 = 2 := by
    rw [← hsum]
    omega
  have ht3 : t % 3 = 1 := by omega
  rw [ht]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

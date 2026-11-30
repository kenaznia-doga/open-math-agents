import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For odd q, 2^(2*q) = 4^q. -/
private theorem pow_eq {q : ℕ} : 2 ^ (2 * q) = 4 ^ q := by
  rw [pow_mul]

/-- 4^q mod 3 = 1 for any q. -/
private theorem four_pow_mod_three (q : ℕ) : (4 : ℕ) ^ q % 3 = 1 := by
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hh := h.pow q
  rw [Nat.ModEq] at hh
  simpa using hh

/-- For q ≡ 3 mod 4, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq4 : q % 4 = 3) : 5 ∣ 4 ^ q + 1 := by
  have h : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hh := h.pow q
  rw [Nat.ModEq] at hh
  have hq' : 4 ^ q % 5 = 4 := by
    have := hh
    rw [show (4:ℕ)^q % 5 = 4 % 5 by exact this]
    omega
  omega

/-- (4^q + 1)/5 is an integer and congruent to 2 mod 3 when q ≡ 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq8 : q % 8 = 3) :
    ((4 ^ q + 1) / 5) % 3 = 2 := by
  have hq4 : q % 4 = 3 := by omega
  have h5 : 5 ∣ 4 ^ q + 1 := five_dvd hq4
  have hmod4 : 4 ^ q % 3 = 1 := four_pow_mod_three q
  obtain ⟨t, ht⟩ := h5
  have hmain : (4 ^ q + 1) % 3 = 2 := by omega
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmain
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.pow_eq]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

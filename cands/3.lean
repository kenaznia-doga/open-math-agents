import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- 4 ≡ 1 mod 3, so 4^q ≡ 1 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} :
    (2 ^ (2 * q)) % 3 = 1 := by
  have : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [this]
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have := h.pow q
  rw [Nat.ModEq] at this
  simpa using this

/-- 4^q + 1 ≡ 2 mod 3. -/
private theorem four_pow_add_one_mod_three {q : ℕ} :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h := four_pow_mod_three (q := q)
  omega

/-- When q is odd, 5 divides 4^q + 1. -/
private theorem five_dvd_four_pow_add_one {q : ℕ} (hq2 : q % 2 = 1) :
    5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have heq : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [heq]
  have h : (4 : ℕ) ≡ (-1 : ℕ) [MOD 5] := by decide
  have h1 : (4 : ℕ) ^ q ≡ (-1 : ℕ) ^ q [MOD 5] := h.pow q
  have hqodd : (-1 : ℕ) ^ q = 5 - 1 := by
    rcases hq4 with h | h <;> rw [show q = 4*(q/4) + 1 ∨ q = 4*(q/4) + 3 by omega]
    · rcases (by omega : q = 4*(q/4)+1) with rfl <;> simp [pow_succ, pow_mul]
    · rcases (by omega : q = 4*(q/4)+3) with rfl <;> simp [pow_succ, pow_mul]
  rw [hqodd] at h1
  rw [Nat.ModEq] at h1
  have : (4 ^ q) % 5 = 4 := by omega
  omega

/-- The quotient (4^q+1)/5 is congruent to 2 mod 3 when q is odd. -/
private theorem quotient_mod_three {q : ℕ} (hq2 : q % 2 = 1) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd_four_pow_add_one hq2
  have hmod := four_pow_add_one_mod_three (q := q)
  obtain ⟨t, ht⟩ := h5
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have hq2 : q % 2 = 1 := by omega
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq2
  · simp only [pow_one]
    exact dvd_rfl

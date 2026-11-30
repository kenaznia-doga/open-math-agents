import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- 5 divides 4^n + 1 whenever n is odd. -/
private theorem five_dvd {n : ℕ} (hn : n % 2 = 1) : 5 ∣ 4 ^ n + 1 := by
  have hn0 : n ≠ 0 := by omega
  have hmod : 4 ^ n % 5 = 4 := by
    have h : (4 : ℕ) ≡ 4 [MOD 5] := by decide
    have := h.pow n
    rw [Nat.ModEq] at this
    have : 4 ^ n % 5 = 4 % 5 := this
    omega
  omega

/-- 4^n is congruent to 1 mod 3 for every n. -/
private theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have := h.pow n
  rw [Nat.ModEq] at this
  have : 4 ^ n % 3 = 1 % 3 := this
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · -- (2^(2*q)+1)/5 = (4^q+1)/5, and 4^q+1 ≡ 2 mod 3, so the quotient ≡ 2 mod 3.
    have hq2 : q % 2 = 1 := by omega
    have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
      have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [he]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.five_dvd hq2
    have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
      have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [he]
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.four_pow_mod_three q
      omega
    obtain ⟨t, ht⟩ := h5
    have ht2 : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
    have : t % 3 = 1 := by omega
    omega
  · simp only [pow_one]
    exact dvd_rfl

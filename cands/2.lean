import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q ≡ 3 mod 8, 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (4 ^ q + 1) % 3 = 2 := by
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have h := h4.pow q
  rw [Nat.ModEq] at h
  have h4q : 4 ^ q % 3 = 1 := by
    rw [show (4:ℕ)^q % 3 = 1 % 3 by exact h]; norm_num
  omega

/-- For q ≡ 3 mod 8, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 4 ^ q + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have h := h4.pow q
  rw [Nat.ModEq] at h
  have h4q : 4 ^ q % 5 = 4 := by
    rw [show (4:ℕ)^q % 5 = 4 % 5 by exact h]; norm_num
  omega

/-- For q ≡ 3 mod 8, (4^q+1)/5 ≡ 2 mod 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((4 ^ q + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h5t : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [ht, Nat.mul_div_cancel_left t (by decide : 0 < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have h5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.five_dvd hq8
  refine ⟨1, (4 ^ q + 1) / 5, ?_, ?_⟩
  · rw [show 2 ^ (2 * 1) = 4 by norm_num, pow_one]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · rw [show 2 ^ (2 * 1) = 4 by norm_num, pow_one]
    exact dvd_rfl

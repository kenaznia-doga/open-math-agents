import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q ≡ 3 (mod 8), 4^q ≡ 1 (mod 3), so 4^q + 1 ≡ 2 (mod 3). -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [he]
    have hmod : (4 : ℕ) ^ q % 3 = (4 % 3) ^ q % 3 := Nat.pow_mod 4 q 3
    rw [hmod]
    norm_num
  omega

/-- For q odd, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) :
    5 ∣ 2 ^ (2 * q) + 1 := by
  have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [he]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hmod : (4 : ℕ) ^ q % 5 = (4 % 5) ^ q % 5 := Nat.pow_mod 4 q 5
  have h4 : (4 : ℕ) ^ q % 5 = 4 := by
    rw [hmod]
    norm_num
    rcases hq4 with h | h
    · rw [show q = 4 * (q / 4) + 1 by omega, pow_add, pow_mul]
      norm_num
    · rw [show q = 4 * (q / 4) + 3 by omega, pow_add, pow_mul]
      norm_num
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q ≡ 3 (mod 8). -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 2 ^ (2 * q) + 1 := five_dvd hq2
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have hm : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

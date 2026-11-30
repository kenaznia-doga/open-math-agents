import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 2^(2q) is congruent to 1 mod 3. -/
private theorem pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [he]
    have h : (4 : ℕ) ^ q % 3 = 1 := by
      have h4 : (4 : ℕ) % 3 = 1 := by norm_num
      rw [Nat.pow_mod]
      simp [h4]
    exact h
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
    have he : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [he]
    have hq4 : q % 4 = 3 := by omega
    have h : (4 : ℕ) ^ q % 5 = 4 := by
      rw [Nat.pow_mod]
      have : (4 : ℕ) % 5 = 4 := by norm_num
      rw [this]
      -- 4^q mod 5 where q ≡ 3 mod 4
      have hq4' : q = 4 * (q / 4) + 3 := by omega
      conv => lhs; rw [hq4']
      rw [pow_add, pow_mul]
      norm_num
    omega
  have hmod := pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h5t : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have h5mod : (5 : ℕ) % 3 = 2 := by norm_num
  rw [Nat.mul_mod, h5mod] at h5t
  -- 2 * (t % 3) ≡ 2 mod 3, so t % 3 = 1
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

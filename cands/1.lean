import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- 2^(2*q) mod 3 = 1 for any q. -/
private theorem two_pow_mod_three (q : ℕ) : 2 ^ (2 * q) % 3 = 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) % 3 = 1 := by norm_num
  have := Nat.pow_mod 4 q 3
  rw [h4] at this
  rw [this]
  simp

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with h | h
  · have : 4 ^ q % 5 = 4 := by
      have := Nat.pow_mod 4 q 5
      rw [show (4:ℕ) % 5 = 4 by norm_num] at this
      rw [this]
      have : 4 ^ q = 4 ^ (4 * (q / 4) + 1) := by
        conv_lhs => rw [show q = 4 * (q / 4) + q % 4 by omega, h]
      rw [this, pow_add, pow_mul]
      have h44 : (4:ℕ)^4 % 5 = 1 := by norm_num
      have h1 : ((4:ℕ)^4)^(q/4) % 5 = 1 := by
        rw [Nat.pow_mod, h44]; simp
      rw [Nat.mul_mod, h1]
      norm_num
    omega
  · have : 4 ^ q % 5 = 4 := by
      have : 4 ^ q = 4 ^ (4 * (q / 4) + 3) := by
        conv_lhs => rw [show q = 4 * (q / 4) + q % 4 by omega, h]
      rw [this, pow_add, pow_mul]
      have h44 : (4:ℕ)^4 % 5 = 1 := by norm_num
      have h1 : ((4:ℕ)^4)^(q/4) % 5 = 1 := by
        rw [Nat.pow_mod, h44]; simp
      rw [Nat.mul_mod, h1]
      norm_num
    omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 2 ^ (2 * q) + 1 := five_dvd hq2
  have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
    have h1 := two_pow_mod_three q
    omega
  obtain ⟨t, ht⟩ := h5
  have hdiv : (2 ^ (2 * q) + 1) / 5 = t := by
    rw [ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)]
  rw [hdiv]
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

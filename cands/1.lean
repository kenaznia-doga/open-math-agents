import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q congruent to 3 mod 8, the number 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have h4 : (2 : ℕ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [h4]
    have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hp := h.pow q
    rw [Nat.ModEq] at hp
    simpa using hp
  omega

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h4 : (2 : ℕ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have h : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hp := h.pow q
  rw [Nat.ModEq] at hp
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hval : 4 ^ q % 5 = 4 := by
    rcases hq4 with h | h
    · have : 4 ^ q % 5 = 4 ^ (q % 4) % 5 := by
        conv_lhs => rw [show q = 4 * (q / 4) + q % 4 from by omega]
        rw [pow_add, pow_mul]
        have : (4 : ℕ) ^ 4 ≡ 1 [MOD 5] := by decide
        rw [Nat.ModEq] at this
        rw [show (4:ℕ)^4 = 256 from by norm_num] at this
        have h1 : (256 : ℕ) ^ (q / 4) % 5 = 1 := by
          rw [show (256:ℕ) = 5 * 51 + 1 from by norm_num]
          simp [Nat.add_mul_mod_self_left, Nat.one_pow]
        rw [show (4:ℕ)^(4*(q/4)) = (4^4)^(q/4) from by rw [pow_mul]]
        rw [show (4:ℕ)^4 = 256 from by norm_num, h1]
        omega
      rw [this, h]
      decide
    · have : 4 ^ q % 5 = 4 ^ (q % 4) % 5 := by
        conv_lhs => rw [show q = 4 * (q / 4) + q % 4 from by omega]
        rw [pow_add, pow_mul]
        have h1 : (256 : ℕ) ^ (q / 4) % 5 = 1 := by
          rw [show (256:ℕ) = 5 * 51 + 1 from by norm_num]
          simp [Nat.add_mul_mod_self_left, Nat.one_pow]
        rw [show (4:ℕ)^(4*(q/4)) = (4^4)^(q/4) from by rw [pow_mul]]
        rw [show (4:ℕ)^4 = 256 from by norm_num, h1]
        omega
      rw [this, h]
      decide
  rw [← Nat.modEq_zero_iff_dvd]
  rw [Nat.ModEq]
  omega

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h5t : 5 * t = 2 ^ (2 * q) + 1 := ht.symm
  have hq3 : q % 4 = 3 := by omega
  have h4 : (2 : ℕ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  have hval : 4 ^ q % 5 = 4 := by
    conv_lhs => rw [show q = 4 * (q / 4) + q % 4 from by omega]
    rw [pow_add, pow_mul]
    have h1 : (256 : ℕ) ^ (q / 4) % 5 = 1 := by
      rw [show (256:ℕ) = 5 * 51 + 1 from by norm_num]
      simp [Nat.add_mul_mod_self_left, Nat.one_pow]
    rw [show (4:ℕ)^(4*(q/4)) = (4^4)^(q/4) from by rw [pow_mul]]
    rw [show (4:ℕ)^4 = 256 from by norm_num, h1]
    rw [hq3]; decide
  have htmod : t % 5 = 1 := by
    have : 5 * t % 5 = (2 ^ (2 * q) + 1) % 5 := by rw [h5t]
    rw [h4, hval] at this
    simp at this
    omega
  have : 5 * t % 3 = 2 := by rw [h5t]; exact hmod
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl

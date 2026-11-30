import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · -- (4^q + 1)/5 is congruent to 2 mod 3
    have hq2 : q % 2 = 1 := by omega
    have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
      have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [e]
      have hq4 : q % 4 = 3 := by omega
      obtain ⟨m, hm⟩ : ∃ m, q = 4 * m + 3 := ⟨q / 4, by omega⟩
      rw [hm, pow_add, pow_mul]
      have : (4 : ℕ) ^ 4 = 256 := by norm_num
      have h256 : (256 : ℕ) % 5 = 1 := by norm_num
      rw [this]
      have h : (256 ^ m) % 5 = 1 := by
        have : (256 : ℕ) ≡ 1 [MOD 5] := by decide
        have hh := this.pow m
        rw [Nat.ModEq] at hh
        simpa using hh
      have h4 : (4 : ℕ) ^ 3 % 5 = 4 := by norm_num
      have := Nat.mul_mod (256 ^ m) (4 ^ 3) 5
      rw [h, h4] at this
      omega
    have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
      have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [e]
      have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have hh := this.pow q
      rw [Nat.ModEq] at hh
      have h4 : (4 : ℕ) ^ q % 3 = 1 := by simpa using hh
      omega
    obtain ⟨t, ht⟩ := h5
    have h5t : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
    have : t % 3 = 1 := by omega
    omega
  · -- x divides the quotient
    exact dvd_rfl

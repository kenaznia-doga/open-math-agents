import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2^(2*q)+1, ?_, ?_⟩
  · have hqodd : q % 2 = 1 := by omega
    have h2 : 2 ^ (2*q) = 4 ^ q := by
      rw [pow_mul]
      norm_num
    rw [h2]
    have h4mod : (4 : ℕ) % 3 = 1 := by norm_num
    rw [Nat.pow_mod, h4mod]
    simp
  · have hqodd : q % 2 = 1 := by omega
    have h5dvd : 5 ∣ 2^(2*q)+1 := by
      have h2 : 2^(2*q) = 4^q := by
        rw [pow_mul]
        norm_num
      rw [h2]
      have hq' : Odd q := by
        rw [Nat.odd_iff]
        omega
      have h4mod : (4 : ℕ) ≡ 5 - 1 [MOD 5] := by decide
      have h4pow : (4 : ℕ)^q ≡ (5 - 1)^q [MOD 5] := h4mod.pow q
      have hneg : (5 - 1 : ℕ)^q = 5 - 1 := by
        have h4eq : (5 - 1 : ℕ) = 4 := by norm_num
        rw [h4eq]
        have h4eq' : (4 : ℕ) = 5 - 1 := by norm_num
        rw [h4eq']
        exact hq'.neg_one_pow
      rw [hneg] at h4pow
      omega
    have hpow : 2^(2*q^1) = 2^(2*q) := by norm_num
    rw [hpow]
    have heq : 2^(2*q)+1 = 5 * ((2^(2*q)+1)/5) := by
      rw [Nat.mul_div_cancel' h5dvd]
    rw [heq]
    exact dvd_mul_right 5 _
